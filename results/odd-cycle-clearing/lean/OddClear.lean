import Lean.Elab.Tactic.Omega

namespace OddClear

/-- A pebble ancestry records a merge direction and both consumed ancestries. -/
inductive Ancestry where
  | leaf
  | fork (right : Bool) (left child : Ancestry)

def shift (y : Int) (r : Bool) : Int := if r then y+1 else y-1

def count : Ancestry → Nat
  | .leaf => 1
  | .fork _ l r => count l + count r

def All (p : Int → Prop) : Ancestry → Int → Prop
  | .leaf, y => p y
  | .fork s l r, y => All p l (shift y s) ∧ All p r (shift y s)

theorem all_map {p q : Int → Prop} (h : ∀ y, p y → q y)
    (t : Ancestry) (y : Int) (ht : All p t y) : All q t y := by
  induction t generalizing y with
  | leaf => exact h y ht
  | fork s l r il ir => exact ⟨il _ ht.1, ir _ ht.2⟩

theorem positive (t : Ancestry) : 0 < count t := by
  induction t with
  | leaf => decide
  | fork _ _ _ il ir => simp [count]; omega

/-- An ancestry has a leaf within a distance that can be paid for by its leaf count. -/
theorem small_leaf {p : Int → Prop} (t : Ancestry) (y : Int) (ht : All p t y) :
    ∃ z : Int, ∃ d : Nat, p z ∧ z - y ≤ d ∧ y - z ≤ d ∧ 2^d ≤ count t := by
  induction t generalizing y with
  | leaf => exact ⟨y, 0, ht, by omega, by omega, by decide⟩
  | fork s l r il ir =>
    have go : ∀ (u v : Nat) (z : Int) (d : Nat),
        u ≤ v → p z → z - shift y s ≤ d → shift y s - z ≤ d → 2^d ≤ u →
        ∃ k : Int, ∃ e : Nat, p k ∧ k - y ≤ e ∧ y - k ≤ e ∧ 2^e ≤ u+v := by
      intro u v z d huv hp hz hy hd
      refine ⟨z, d+1, hp, ?_, ?_, ?_⟩
      · cases s <;> simp [shift] at hz <;> omega
      · cases s <;> simp [shift] at hy <;> omega
      · rw [Nat.pow_succ]
        omega
    change All p l (shift y s) ∧ All p r (shift y s) at ht
    by_cases h : count l ≤ count r
    · obtain ⟨z,d,hp,hz,hy,hd⟩ := il _ ht.1
      exact go _ _ z d h hp hz hy hd
    · obtain ⟨z,d,hp,hz,hy,hd⟩ := ir _ ht.2
      simpa [count, Nat.add_comm] using go _ _ z d (by omega) hp hz hy hd

theorem mono_charge (t : Ancestry) (y b : Int)
    (ht : All (fun z => z % 2 = b) t y) :
    count t % 3 = if y % 2 = b then 1 else 2 := by
  induction t generalizing y with
  | leaf =>
      change y % 2 = b at ht
      simp [ht, count]
  | fork s l r il ir =>
      change All (fun z => z % 2 = b) l (shift y s) ∧
        All (fun z => z % 2 = b) r (shift y s) at ht
      have hflip : shift y s % 2 = 1 - y % 2 := by cases s <;> simp [shift] <;> omega
      have b_range : 0 ≤ b ∧ b < 2 := by
        obtain ⟨z, _, hz, _⟩ := small_leaf l (shift y s) ht.1
        omega
      have h1 := il (shift y s) ht.1
      have h2 := ir (shift y s) ht.2
      rw [hflip] at h1 h2
      simp only [count]
      split <;> split at h1 <;> split at h2 <;> omega

/-- Opposite parity positions in the fiber over origin are at least one period apart. -/
theorem separation (N : Nat) (a b y : Int) (d e : Nat)
    (ha : ∃ i : Int, a = (N : Int)*i) (hb : ∃ j : Int, b = (N : Int)*j)
    (hne : a % 2 ≠ b % 2)
    (h1 : a-y ≤ d) (h2 : y-a ≤ d) (h3 : b-y ≤ e) (h4 : y-b ≤ e) :
    N ≤ d+e := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨j, hj⟩ := hb
  have hij : i ≠ j := by intro he; apply hne; rw [hi,hj,he]
  have hn : (0 : Int) ≤ (N : Int) := by omega
  by_cases h : i < j
  · have hm := Int.mul_le_mul_of_nonneg_left (show i+1 ≤ j by omega) hn
    rw [Int.mul_add, Int.mul_one] at hm
    omega
  · have hm := Int.mul_le_mul_of_nonneg_left (show j+1 ≤ i by omega) hn
    rw [Int.mul_add, Int.mul_one] at hm
    omega

theorem powers (n d e : Nat) (hs : 2*n+1 ≤ d+e) :
    3*2^n ≤ 2^d + 2^e := by
  have hd0 := Nat.zero_le (2^d)
  have he0 := Nat.zero_le (2^e)
  have hp : 2^(n+2) = 4*2^n := by
    rw [Nat.pow_add]
    simp
    omega
  by_cases h₁ : n+2 ≤ d
  · have h := Nat.pow_le_pow_right (show 0 < 2 by decide) h₁
    rw [hp] at h
    omega
  by_cases h₂ : n+2 ≤ e
  · have h := Nat.pow_le_pow_right (show 0 < 2 by decide) h₂
    rw [hp] at h
    omega
  have h₃ : 2^(n+1) = 2*2^n := by
    rw [Nat.pow_succ]
    omega
  by_cases h₄ : n+1 ≤ d
  · have h := Nat.pow_le_pow_right (show 0 < 2 by decide) h₄
    have h' := Nat.pow_le_pow_right (show 0 < 2 by decide) (show n ≤ e by omega)
    rw [h₃] at h
    omega
  · have h := Nat.pow_le_pow_right (show 0 < 2 by decide) (show n+1 ≤ e by omega)
    have h' := Nat.pow_le_pow_right (show 0 < 2 by decide) (show n ≤ d by omega)
    rw [h₃] at h
    omega

def Fiber (N : Nat) (y : Int) : Prop := ∃ k : Int, y = (N : Int)*k

theorem mixed_bound (n : Nat) (t : Ancestry) (y : Int)
    (ht : All (Fiber (2*n+1)) t y) :
    (∃ b : Int, All (fun z => z % 2 = b) t y) ∨ 3*2^n ≤ count t := by
  induction t generalizing y with
  | leaf => exact Or.inl ⟨y % 2, rfl⟩
  | fork s l r il ir =>
    change All (Fiber (2*n+1)) l (shift y s) ∧ All (Fiber (2*n+1)) r (shift y s) at ht
    rcases il _ ht.1 with ⟨b, hb⟩ | hbig
    · rcases ir _ ht.2 with ⟨c, hc⟩ | hbig
      · by_cases h : b = c
        · subst c
          exact Or.inl ⟨b,hb,hc⟩
        · have hl : All (fun z => Fiber (2*n+1) z ∧ z % 2 = b) l (shift y s) := by
            exact all_and l _ ht.1 hb
          have hr : All (fun z => Fiber (2*n+1) z ∧ z % 2 = c) r (shift y s) := by
            exact all_and r _ ht.2 hc
          obtain ⟨a,d,⟨ha,hba⟩,h1,h2,hd⟩ := small_leaf l _ hl
          obtain ⟨a',e,⟨ha',hca⟩,h3,h4,he⟩ := small_leaf r _ hr
          have hsep := separation (2*n+1) a a' (shift y s) d e ha ha' (by omega) h1 h2 h3 h4
          have hpow := powers n d e hsep
          exact Or.inr (by simp only [count]; omega)
      · exact Or.inr (by simp only [count]; omega)
    · exact Or.inr (by simp only [count]; omega)
where
  all_and {p q : Int → Prop} (u : Ancestry) (z : Int) (hp : All p u z)
      (hq : All q u z) : All (fun a => p a ∧ q a) u z := by
    induction u generalizing z with
    | leaf => exact ⟨hp,hq⟩
    | fork s l r il ir => exact ⟨il _ hp.1 hq.1, ir _ hp.2 hq.2⟩

theorem lifted_lower_bound (n : Nat) (t : Ancestry) (y : Int)
    (ht : All (Fiber (2*n+1)) t y) (hmod : count t % 3 = 0) :
    3*2^n ≤ count t := by
  rcases mixed_bound n t y ht with ⟨b, hb⟩ | h
  · have h := mono_charge t y b hb
    rw [hmod] at h
    split at h <;> omega
  · exact h

theorem obstructed_pure_pile (n : Nat) (t : Ancestry) (y : Int)
    (ht : All (Fiber (2*n+1)) t y) :
    count t ≠ 3*2^n-3 := by
  intro h
  have hpos : 0 < 2^n := Nat.pow_pos (by decide)
  have hmod : count t % 3 = 0 := by omega
  have hbad := lifted_lower_bound n t y ht hmod
  omega

#print axioms lifted_lower_bound
#print axioms obstructed_pure_pile


/-- Standard cyclic adjacency: the source lies one modular step from the destination. -/
def Adj (N : Nat) (u v : Fin N) : Prop :=
  ∃ s : Bool, shift (v.val : Int) s % (N : Int) = (u.val : Int)

/-- A legal move removes two pebbles at its source and inserts one at its destination.
Lists represent multisets through permutation equivalence. -/
inductive Move (N : Nat) : List (Fin N) → List (Fin N) → Prop where
  | step {c d tail : List (Fin N)} {u v : Fin N} :
      Adj N u v → c.Perm (u::u::tail) → (v::tail).Perm d → Move N c d

/-- Zero or more legal moves. -/
inductive Play (N : Nat) : List (Fin N) → List (Fin N) → Prop where
  | refl (c) : Play N c c
  | next {c d e} : Play N c d → Move N d e → Play N c e

def At (N : Nat) (v : Fin N) (t : Ancestry) : Prop :=
  ∀ y : Int, Fiber N (y - (v.val : Int)) → All (Fiber N) t y

/-- Assign an ancestry to every current pebble, keeping the total number of leaves. -/
inductive Forest (N : Nat) : List (Fin N) → Nat → Prop where
  | nil : Forest N [] 0
  | cons {v t c m} : At N v t → Forest N c m → Forest N (v::c) (count t + m)

theorem forest_perm {N : Nat} {c d : List (Fin N)} (hp : c.Perm d) :
    ∀ {m}, Forest N c m → Forest N d m := by
  induction hp with
  | nil => intro _ h; exact h
  | cons _ _ ih =>
    intro _ h
    cases h with
    | cons ht hf => exact .cons ht (ih hf)
  | swap _ _ _ =>
    intro _ h
    cases h with
    | cons ht hf =>
      cases hf with
      | cons hu hg =>
        simpa only [Nat.add_left_comm] using Forest.cons hu (Forest.cons ht hg)
  | trans _ _ ih₁ ih₂ => intro _ h; exact ih₂ (ih₁ h)

theorem at_fork {N : Nat} {u v : Fin N} {l r : Ancestry}
    (he : Adj N u v) (hl : At N u l) (hr : At N u r) :
    ∃ t, At N v t ∧ count t = count l + count r := by
  obtain ⟨s, hs⟩ := he
  refine ⟨.fork s l r, ?_, rfl⟩
  intro y hy
  obtain ⟨k, hk⟩ := hy
  have hz := Int.emod_add_mul_ediv (shift (v.val : Int) s) (N : Int)
  rw [hs] at hz
  have hh : Fiber N (shift y s - (u.val : Int)) := by
    refine ⟨k + shift (v.val : Int) s / (N : Int), ?_⟩
    rw [Int.mul_add]
    cases s <;> simp [shift] at hz ⊢ <;> omega
  exact ⟨hl _ hh, hr _ hh⟩

theorem preserve {N : Nat} {c d : List (Fin N)} {m : Nat}
    (h : Move N c d) (hf : Forest N c m) : Forest N d m := by
  cases h with
  | step he h₁ h₂ =>
    have f := forest_perm h₁ hf
    cases f with
    | cons ht f =>
      cases f with
      | cons hu f =>
        obtain ⟨t, ha, hc⟩ := at_fork he ht hu
        apply forest_perm h₂
        simpa only [hc, Nat.add_assoc] using Forest.cons ha f

theorem preserve_play {N : Nat} {c d : List (Fin N)} {m : Nat}
    (h : Play N c d) (hf : Forest N c m) : Forest N d m := by
  induction h with
  | refl => exact hf
  | next _ hm ih => exact preserve hm ih

def origin (n : Nat) : Fin (2*n+1) := ⟨0, by omega⟩

theorem forest_pile (n k : Nat) :
    Forest (2*n+1) (List.replicate k (origin n)) k := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [List.replicate_succ]
    have h : At (2*n+1) (origin n) .leaf := by
      intro y hy
      simpa [origin, All] using hy
    simpa [count, Nat.add_comm] using Forest.cons h ih

theorem forest_singleton {N m : Nat} {v : Fin N} (f : Forest N [v] m) :
    ∃ t, At N v t ∧ count t = m := by
  cases f with
  | cons h f =>
    cases f
    exact ⟨_, h, by simp⟩

/-- For every odd cycle, the pure pile of size \(3\cdot2^n-3\) cannot clear. -/
theorem no_pure_pile_clear (n : Nat) (v : Fin (2*n+1)) :
    ¬ Play (2*n+1) (List.replicate (3*2^n-3) (origin n)) [v] := by
  intro hp
  have f := preserve_play hp (forest_pile n (3*2^n-3))
  obtain ⟨t, h, hc⟩ := forest_singleton f
  have hzero : Fiber (2*n+1) ((v.val : Int) - (v.val : Int)) :=
    ⟨0, by simp⟩
  exact obstructed_pure_pile n t _ (h _ hzero) hc

#print axioms no_pure_pile_clear


theorem finrange_nodup (N : Nat) : (List.finRange N).Nodup := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.finRange_succ, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro h
      obtain ⟨x, _, hx⟩ := List.mem_map.mp h
      have he := congrArg Fin.val hx
      simp at he
    · exact List.pairwise_map.mpr (ih.imp (fun h he => h (Fin.succ_inj.mp he)))

theorem nodup_length_le {α : Type} [BEq α] [LawfulBEq α] {l r : List α}
    (hn : l.Nodup) (hs : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hn
    have hmem := hs (List.mem_cons_self)
    have he := (List.perm_cons_erase hmem).length_eq
    have hsub : l ⊆ r.erase a := by
      intro x hx
      have hne : x ≠ a := by intro eq; subst x; exact ha hx
      exact (List.mem_erase_of_ne hne).mpr (hs (List.mem_cons_of_mem a hx))
    have hr := ih hl hsub
    simp only [List.length_cons] at he ⊢
    omega

theorem duplicate_split {α : Type} [BEq α] [LawfulBEq α] {l : List α}
    (hn : ¬l.Nodup) : ∃ a tail, l.Perm (a::a::tail) := by
  induction l with
  | nil => simp at hn
  | cons a l ih =>
    by_cases ha : a ∈ l
    · exact ⟨a, l.erase a, List.Perm.cons a (List.perm_cons_erase ha)⟩
    · have hnl : ¬l.Nodup := fun h => hn (List.nodup_cons.mpr ⟨ha,h⟩)
      obtain ⟨b,t,hb⟩ := ih hnl
      exact ⟨b, a::t, (List.Perm.cons a hb).trans
        ((List.Perm.swap b a (b::t)).trans (.cons b (.swap b a t)))⟩

theorem move_from_large {N : Nat} {c : List (Fin N)} (h : N < c.length) :
    ∃ d, Move N c d ∧ d.length + 1 = c.length := by
  have hn : ¬ c.Nodup := by
    intro hn
    have hsub : c ⊆ List.finRange N := by
      intro v _
      apply List.mem_iff_getElem.mpr
      exact ⟨v.val, by simp, by simp⟩
    have hh := nodup_length_le hn hsub
    rw [List.length_finRange] at hh
    omega
  obtain ⟨u,t,ht⟩ := duplicate_split hn
  have hi := u.isLt
  let v : Fin N := ⟨if u.val = 0 then N-1 else u.val-1, by split <;> omega⟩
  have hadj : Adj N u v := by
    refine ⟨true, ?_⟩
    by_cases hz : u.val = 0
    · have he : (v.val : Int)+1 = N := by simp only [v, if_pos hz]; omega
      simp [shift, he, hz]
    · have he : (v.val : Int)+1 = u.val := by simp only [v, if_neg hz]; omega
      simp only [shift, if_true, he]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  refine ⟨v::t, .step hadj ht (List.Perm.refl _), ?_⟩
  have hlen := ht.length_eq
  simp only [List.length_cons] at hlen ⊢
  omega

theorem play_trans {N : Nat} {c d e : List (Fin N)}
    (h₁ : Play N c d) (h₂ : Play N d e) : Play N c e := by
  induction h₂ with
  | refl => exact h₁
  | next _ hm ih => exact .next ih hm

def AllClear (N t : Nat) : Prop :=
  ∀ c : List (Fin N), c.length = t → ∃ v : Fin N, Play N c [v]

theorem allclear_up {N t : Nat} (hN : N ≤ t) (hc : AllClear N t) (k : Nat) :
    AllClear N (t+k) := by
  induction k with
  | zero => simpa using hc
  | succ k ih =>
    intro c hlen
    obtain ⟨d,hm,hd⟩ := move_from_large (show N < c.length by omega)
    obtain ⟨v,hv⟩ := ih d (by omega)
    exact ⟨v, play_trans (.next (.refl _) hm) hv⟩

theorem no_move_nodup {N : Nat} {c d : List (Fin N)} (hn : c.Nodup) :
    ¬ Move N c d := by
  intro hm
  cases hm with
  | step _ hp _ => simpa [List.nodup_cons] using hp.nodup hn

theorem play_nodup_eq {N : Nat} {c d : List (Fin N)} (hn : c.Nodup) (hp : Play N c d) :
    d = c := by
  induction hp with
  | refl => rfl
  | next _ hm ih =>
    subst ih
    exact False.elim (no_move_nodup hn hm)

theorem no_allclear_small {N t : Nat} (ht : 2 ≤ t) (hN : t ≤ N) :
    ¬ AllClear N t := by
  intro hc
  let c := (List.finRange N).take t
  have hl : c.length = t := List.length_take_of_le (by simpa using hN)
  have hn : c.Nodup := (List.take_sublist t (List.finRange N)).nodup (finrange_nodup N)
  obtain ⟨v,hv⟩ := hc c hl
  have he := play_nodup_eq hn hv
  have hlen := congrArg List.length he
  simp only [List.length_cons, List.length_nil, Nat.zero_add] at hlen
  omega

/-- No allowed exact total below the manuscript's claimed threshold is universal. -/
theorem clearing_lower_bound {n t : Nat} (ht : 2 ≤ t) (hsmall : t < 3*2^n-2) :
    ¬ AllClear (2*n+1) t := by
  intro hc
  by_cases hN : t ≤ 2*n+1
  · exact no_allclear_small ht hN hc
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show t ≤ 3*2^n-3 by omega)
    have hall := allclear_up (show 2*n+1 ≤ t by omega) hc k
    rw [← hk] at hall
    obtain ⟨v,hv⟩ := hall _ (List.length_replicate)
    exact no_pure_pile_clear n v hv

#print axioms clearing_lower_bound

end OddClear
