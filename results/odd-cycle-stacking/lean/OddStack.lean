import Std

/-! Exact ordinary stacking numbers of C₃ and C₅. Vertices are listed in cyclic order. -/
namespace OddStack
abbrev Config := List Nat

/-- Remove two pebbles at index i, failing if the index or pair is absent. -/
def takeTwo : Config → Nat → Option Config
  | [], _ => none
  | x :: xs, 0 => if 2 ≤ x then some ((x-2)::xs) else none
  | x :: xs, i+1 => (takeTwo xs i).map (x :: ·)

/-- Place one pebble at index j. -/
def putOne : Config → Nat → Option Config
  | [], _ => none
  | x :: xs, 0 => some ((x+1)::xs)
  | x :: xs, i+1 => (putOne xs i).map (x :: ·)

theorem takeTwo_sum {xs ys : Config} {i : Nat} (h : takeTwo xs i = some ys) :
    ys.sum + 2 = xs.sum := by
  induction xs generalizing i ys with
  | nil => simp [takeTwo] at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp [takeTwo] at h
      obtain ⟨hx, h⟩ := h
      subst ys
      simp
      omega
    | succ i =>
      cases he : takeTwo xs i with
      | none => simp [takeTwo, he] at h
      | some zs =>
        simp [takeTwo, he] at h
        subst ys
        have := ih he
        simp
        omega

theorem putOne_sum {xs ys : Config} {i : Nat} (h : putOne xs i = some ys) :
    ys.sum = xs.sum + 1 := by
  induction xs generalizing i ys with
  | nil => simp [putOne] at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp [putOne] at h
      subst ys
      simp
      omega
    | succ i =>
      cases he : putOne xs i with
      | none => simp [putOne, he] at h
      | some zs =>
        simp [putOne, he] at h
        subst ys
        have := ih he
        simp
        omega

def adjacent (n i j : Nat) : Bool := (i+1)%n == j || (j+1)%n == i

/-- A legal move is witnessed by two adjacent vertices, removal, and placement. -/
def Move (xs ys : Config) : Prop := ∃ i < xs.length, ∃ j < xs.length,
  adjacent xs.length i j = true ∧ ∃ zs, takeTwo xs i = some zs ∧ putOne zs j = some ys

theorem move_decreases {xs ys : Config} (h : Move xs ys) : ys.sum + 1 = xs.sum := by
  obtain ⟨_, _, _, _, _, _, h₁, h₂⟩ := h
  have := takeTwo_sum h₁
  have := putOne_sum h₂
  omega

def successors (xs : Config) : List Config :=
  (List.range xs.length).flatMap fun i =>
    (List.range xs.length).filterMap fun j =>
      if adjacent xs.length i j then (takeTwo xs i).bind (putOne · j) else none

theorem mem_successors {xs ys : Config} : ys ∈ successors xs ↔ Move xs ys := by
  simp only [successors, List.mem_flatMap, List.mem_range, List.mem_filterMap, Move]
  constructor
  · rintro ⟨i, hi, j, hj, h⟩
    split at h
    next ha =>
      cases he : takeTwo xs i with
      | none => simp [he] at h
      | some zs => exact ⟨i, hi, j, hj, ha, zs, he, by simpa [he] using h⟩
    next => contradiction
  · rintro ⟨i, hi, j, hj, ha, zs, h₁, h₂⟩
    exact ⟨i, hi, j, hj, by simp [ha, h₁, h₂]⟩

def concentrated (xs : Config) : Bool := (xs.filter (· != 0)).length == 1

/-- Unbounded inductive reachability, with no external oracle or horizon. -/
inductive Stacks : Config → Prop
  | endHere {xs} : concentrated xs = true → Stacks xs
  | earlier {xs ys} : Move xs ys → Stacks ys → Stacks xs

def wins : Nat → Config → Bool
  | 0, xs => concentrated xs
  | k+1, xs => concentrated xs || (successors xs).any (wins k)

theorem wins_iff {xs : Config} {k : Nat} (hk : xs.sum ≤ k) :
    wins k xs = true ↔ Stacks xs := by
  induction k generalizing xs with
  | zero =>
    constructor
    · exact Stacks.endHere
    · intro h
      cases h with
      | endHere h => exact h
      | earlier h _ =>
        have := move_decreases h
        omega
  | succ k ih =>
    simp only [wins, Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro (h | ⟨ys, hy, h⟩)
      · exact .endHere h
      · have hm := mem_successors.mp hy
        have := move_decreases hm
        exact .earlier hm ((ih (by omega)).mp h)
    · intro h
      cases h with
      | endHere h => exact Or.inl h
      | earlier hm h =>
        have := move_decreases hm
        exact Or.inr ⟨_, mem_successors.mpr hm, (ih (by omega)).mpr h⟩

/-- Enumerate weak compositions of t into n parts. -/
def configs : Nat → Nat → List Config
  | 0, t => if t = 0 then [[]] else []
  | n+1, t => (List.range (t+1)).flatMap fun i => (configs n (t-i)).map (i :: ·)

theorem configs_complete (xs : Config) : xs ∈ configs xs.length xs.sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons, configs, List.mem_flatMap, List.mem_range,
      List.mem_map]
    exact ⟨x, by omega, xs, by simpa using ih, rfl⟩

def Good (n t : Nat) := ∀ xs : Config, xs.length = n → xs.sum = t → Stacks xs

theorem good_of_check {n t : Nat} (h : (configs n t).all (wins t) = true) : Good n t := by
  intro xs hl hs
  have hmem := configs_complete xs
  rw [hl, hs] at hmem
  exact (wins_iff (by omega)).mp ((List.all_eq_true.mp h) xs hmem)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem c3_upper : Good 3 4 := good_of_check (by decide +kernel)
/-- Replay one explicitly specified move. -/
def replayStep (xs : Config) (i j : Nat) : Option Config :=
  if i < xs.length ∧ j < xs.length ∧ adjacent xs.length i j = true
  then (takeTwo xs i).bind (putOne · j) else none

theorem replayStep_valid {xs ys : Config} {i j : Nat}
    (h : replayStep xs i j = some ys) : Move xs ys := by
  unfold replayStep at h
  split at h
  next hg =>
    cases he : takeTwo xs i with
    | none => simp [he] at h
    | some zs => exact ⟨i, hg.1, j, hg.2.1, hg.2.2, zs, he, by simpa [he] using h⟩
  next => contradiction

/-- A base-100 digit encodes 10*source + destination. Fuel only bounds certificate length. -/
def replay : Nat → Nat → Config → Bool
  | 0, _, xs => concentrated xs
  | k+1, code, xs => if concentrated xs then true else
      match replayStep xs (code%100/10) (code%10) with
      | some ys => replay k (code/100) ys
      | none => false

theorem replay_valid {k code : Nat} {xs : Config} (h : replay k code xs = true) :
    Stacks xs := by
  induction k generalizing code xs with
  | zero => exact .endHere h
  | succ k ih =>
    simp only [replay] at h
    split at h
    next hc => exact .endHere hc
    next =>
      split at h
      next ys hs => exact .earlier (replayStep_valid hs) (ih h)
      next => contradiction

def cover (k : Nat) : List Config → List Nat → Bool
  | [], [] => true
  | xs::rest, c::cs => replay k c xs && cover k rest cs
  | _, _ => false

theorem cover_valid {k : Nat} {cs : List Nat} {worlds : List Config}
    (h : cover k worlds cs = true) {xs} (hx : xs ∈ worlds) : Stacks xs := by
  induction worlds generalizing cs with
  | nil => contradiction
  | cons ys rest ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      simp only [cover, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact replay_valid h.1
      · exact ih h.2 hx

private def paths : List Nat := [
0, 3443044040, 34, 344304404034, 3434, 430440403434, 343434, 3443343434,
0, 324343044040, 213243014040, 432332434334, 324304404034, 3443233234, 432332433434, 324343343434,
3423323434, 344304404023, 3423, 430440403423, 343423, 3443343423, 34343423, 23,
324304404023, 3443233223, 432332433423, 324343343423, 3423323423, 432332343423, 342323, 3443342323,
34342323, 344334342323, 2323, 324343342323, 3423322323, 432332342323, 324334342323, 344334232323,
3434232323, 232323, 324334232323, 2332232323, 0, 44010014040, 324312014040, 401001404034,
14034434034, 120140403234, 324312213232, 14040343434, 213243323434, 432312014040, 342312014040, 324343122132,
231201404034, 120140403434, 324312213234, 401021323434, 14034434023, 120140403223, 324343341221, 14040343423,
213243323423, 321221323223, 231201404023, 120140403423, 324312213223, 401021323423, 213243343423, 14040342323,
213243322323, 324334122123, 2332122123, 401021322323, 213243342323, 321221322323, 403410212323, 213232232323,
2312212323, 432332434312, 324304404012, 3443233212, 432332433412, 324343343412, 3423323412, 432332343412,
430440402312, 342312, 3443342312, 34342312, 344334342312, 2312, 432332432312, 324343342312,
3423322312, 432332342312, 324334342312, 34232312, 344334232312, 3434232312, 232312, 432332232312,
324334232312, 2332232312, 433423232312, 23232312, 12, 44010014010, 231201404012, 120140403412,
324312213212, 401021323412, 213243343412, 324343122112, 14040342312, 213243322312, 324334122112, 2332122112,
344323122112, 401021322312, 213243342312, 321221322312, 324312212312, 403410212312, 213232232312, 342312212312,
2312212312, 321221232312, 3443231212, 34231212, 344334231212, 3434231212, 231212, 430440231012,
432332231212, 324334231212, 2332231212, 3423231212, 433423231212, 23231212, 403423231012, 233223231212,
1212, 44010211212, 324312211212, 403410211212, 213232231212, 213243231212, 342312211212, 2312211212,
401021041010, 321221231212, 213223231212, 324323121212, 403423101212, 233223121212, 342323121212, 2323121212,
121212, 41021101212, 213223121212, 1221121212, 0, 440, 430440400440, 14040014034,
3443044034, 4403434, 344304403434, 440343434, 430440343434, 120140400140, 432332430440, 324343044034,
213243014034, 430440233234, 324304403434, 14021323434, 3443044023, 4403423, 344304403423, 440343423,
430440343423, 44034343423, 213243014023, 430440233223, 324304403423, 14021323423, 403423323423, 440342323,
430440342323, 44034342323, 14034342123, 14021322323, 403423322323, 213201102121, 14034212323, 403434232323,
102132212323, 324343120140, 430440100140, 44010014034, 324312014034, 401001403434, 14034433434, 120140323434,
344323120140, 3423120140, 432312014034, 342312014034, 410213234, 231201403434, 324312014023, 401001403423,
14034433423, 120140323423, 213232011021, 342312014023, 410213223, 231201403423, 120140343423, 120140322323,
3404102123, 14034342323, 120140342323, 213201102123, 340410212323, 324343044012, 213243014012, 430440233212,
324304403412, 14021323412, 403423323412, 344304402312, 440342312, 430440342312, 44034342312, 14034342112,
324304402312, 14021322312, 403423322312, 213232230110, 44034232312, 14034212312, 403434232312, 3423230410,
102132212312, 210110212112, 432312014012, 342312014012, 410213212, 231201403412, 120140343412, 14034432312,
120140322312, 3404102112, 14034342312, 231201402312, 120140342312, 213201102112, 14034232312, 340410212312,
102132232312, 430440231212, 44034231212, 14034211212, 403434231212, 120140211212, 3423041012, 102132211212,
403423231212, 213223011012, 1221011012, 410211212, 14034231212, 340410211212, 401021041012, 102132231212,
210110211212, 432304101212, 342304101212, 102121121212, 1201101212, 401001404001, 14034434001, 120140403201,
430440403404, 14040343401, 213243323401, 321221323201, 432332434304, 231201404001, 120140403401, 324312213201,
401021323401, 213243343401, 324343122101, 14040342301, 213243322301, 324334122101, 2332122101, 344323122101,
401021322301, 213243342301, 321221322301, 324312212301, 403410212301, 213232232301, 342312212301, 2312212301,
321221232301, 4401001, 432332431201, 324343341201, 3423321201, 432332341201, 324334341201, 3443231201,
34231201, 344334231201, 3434231201, 231201, 430440231001, 432332231201, 324334231201, 2332231201,
3423231201, 433423231201, 23231201, 403423231001, 233223231201, 1201, 120140401201, 14034431001,
401021321201, 213243341201, 321221321201, 44010211201, 324312211201, 403410211201, 213232231201, 213243231201,
342312211201, 2312211201, 3423231204, 321221231201, 213223231201, 344323121201, 3423121201, 433423121201,
23121201, 324323121201, 403423101201, 233223121201, 342323121201, 2323121201, 121201, 401021121201,
3423121204, 321221121201, 41021101201, 213223121201, 1221121201, 401004101001, 322312121201, 12121201,
1, 44010014001, 324312014001, 401001403401, 14034433401, 120140323401, 430440343404, 432312014001,
342312014001, 410213201, 231201403401, 120140343401, 14034432301, 120140322301, 3404102101, 14034342301,
231201402301, 120140342301, 213201102101, 14034232301, 340410212301, 102132232301, 14040011001, 324304401201,
14021321201, 403423321201, 213232011001, 430440231201, 44034231201, 14034211201, 403434231201, 120140211201,
3423041001, 102132211201, 403423231201, 213223011001, 1221011001, 44010011001, 231201401201, 120140341201,
233212011001, 410211201, 14034231201, 340410211201, 401021041001, 102132231201, 210110211201, 14021121201,
403423121201, 213201101201, 432304101201, 342304101201, 102121121201, 41021121201, 231201101201, 1201101201,
210110121201, 324343120101, 430440100101, 432332120101, 324334120101, 2332120101, 344323120101, 3423120101,
433423120101, 23120101, 324323120101, 403423100101, 233223120101, 342323120101, 2323120101, 120101,
324343120401, 213243120101, 14034100101, 324334120401, 401021120101, 3423120401, 321221120101, 41021100101,
213223120101, 1221120101, 432312120101, 342312120101, 2312120101, 401021120401, 322312120101, 12120101,
432312120401, 342312120401, 122112120101, 101, 4100101, 344304100101, 3404100101, 433404100101,
14021120101, 403423120101, 213201100101, 432304100101, 342304100101, 102121120101, 120140120101, 344304100401,
102132120101, 41021120101, 231201100101, 1201100101, 401004100101, 344304100404, 210110120101, 102112120101,
14010010101, 324312040101, 213212010101, 432312040101, 342312040101, 122112010101, 41010010101, 231212010101,
1212010101, 10101, 410040101, 430410040101, 102112010101, 110010101, 0]

theorem c5_upper : Good 5 8 := by
  intro xs hl hs
  have hm := configs_complete xs
  rw [hl, hs] at hm
  exact cover_valid (k := 8) (cs := paths) (by decide +kernel) hm

/-- A one-off losing configuration is a kernel-checkable counterexample. -/
theorem not_good_of_bad (xs : Config) (h : wins xs.sum xs = false) :
    ¬ Good xs.length xs.sum := by
  intro hg
  have hw := (wins_iff (Nat.le_refl xs.sum)).mpr (hg xs rfl rfl)
  simp [h] at hw

def StackingNumber (n s : Nat) : Prop :=
  2 ≤ s ∧ Good n s ∧ ∀ t, 2 ≤ t → t < s → ¬ Good n t

theorem triangle_exact : StackingNumber 3 4 := by
  refine ⟨by decide, c3_upper, ?_⟩
  intro t ht hu
  have : t = 2 ∨ t = 3 := by omega
  rcases this with rfl | rfl
  · exact not_good_of_bad [1,1,0] (by decide)
  · exact not_good_of_bad [1,1,1] (by decide)

theorem pentagon_exact : StackingNumber 5 8 := by
  refine ⟨by decide, c5_upper, ?_⟩
  intro t ht hu
  have : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_good_of_bad [1,1,0,0,0] (by decide)
  · exact not_good_of_bad [1,1,1,0,0] (by decide)
  · exact not_good_of_bad [1,1,1,1,0] (by decide)
  · exact not_good_of_bad [1,1,1,1,1] (by decide)
  · exact not_good_of_bad [5,0,1,0,0] (by decide)
  · exact not_good_of_bad [5,0,1,1,0] (by decide)

#print axioms triangle_exact
#print axioms pentagon_exact
end OddStack
