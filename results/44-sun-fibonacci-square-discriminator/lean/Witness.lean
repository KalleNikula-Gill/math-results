import Std

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def divisorTest (bound n : Nat) : Bool :=
  n > 1 && (List.range' 2 (bound-1)).all (fun d => d*d > n || n % d != 0)

def modPow (a n m : Nat) : Nat :=
  if hn : n = 0 then 1 % m
  else
    let t := modPow a (n/2) m
    if n % 2 = 0 then (t*t)%m else (t*t*a)%m
termination_by n
decreasing_by omega

theorem modPow_eq (a n m : Nat) : modPow a n m = a^n % m := by
  rw [modPow]
  split
  · rename_i h
    simp [h]
  · rename_i h
    have eqn := modPow_eq a (n/2) m
    simp only [eqn]
    split
    · rename_i hEven
      have hn : n/2 + n/2 = n := by omega
      calc
        _ = (a^(n/2)%m*a^(n/2))%m := Nat.mul_mod_mod _ _ _
        _ = (a^(n/2)*a^(n/2))%m := Nat.mod_mul_mod _ _ _
        _ = _ := by rw [← Nat.pow_add, hn]
    · rename_i hOdd
      have hn : (n/2 + n/2).succ = n := by omega
      let b := a^(n/2)
      calc
        (b%m*(b%m)*a)%m = ((b%m*(b%m))%m * (a%m))%m := Nat.mul_mod _ _ _
        _ = ((b*b)%m*(a%m))%m := by
          rw [Nat.mul_mod_mod (b%m) b m, Nat.mod_mul_mod b b m]
        _ = ((b*b)%m*a)%m := Nat.mul_mod_mod _ _ _
        _ = (b*b*a)%m := Nat.mod_mul_mod _ _ _
        _ = _ := by dsimp [b]; rw [← Nat.pow_add, ← Nat.pow_succ, hn]
termination_by n
decreasing_by omega

def fibAux : Nat → Nat × Nat
  | 0 => (0,1)
  | n+1 => let (a,b) := fibAux n; (b,a+b)
def fib (n : Nat) : Nat := (fibAux n).1

def compactCertificates : List (Nat × Nat) :=
  [(48,24),(49,7),(50,25),(51,17),(52,26),(53,0),(54,27),(55,11),
   (56,28),(57,19),(58,29),(59,0),(60,30),(61,0),(62,31),(63,21),(64,32),(65,13)]

def provesComposite (w : Nat × Nat) : Bool :=
  let (i,d) := w
  let f := fib i
  if d = 0 then modPow 2 (f-1) f != 1
  else let g := fib d; 1 < g && g < f && f % g = 0

theorem compact_fibonacci_arithmetic :
    2*1485607537-1 = fib 47 ∧ fib 65 = 17167680177565 ∧
    fib 65 = 5*233*14736206161 ∧ 2*1485607537 < 14736206161 ∧
    121392^2 ≤ 14736206161 ∧ 14736206161 < 121393^2 ∧
    divisorTest 121392 14736206161 = true := by native_decide

theorem compact_compositeness_certificates :
    compactCertificates.map Prod.fst = List.range' 48 18 ∧
    compactCertificates.all provesComposite = true := by native_decide
/-- Primality in terms of the positive divisors of an integer. -/
def PrimeSpec (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem trial_sound {bound p : Nat} (hc : divisorTest bound p = true)
    (hb : p < (bound+1)*(bound+1)) : PrimeSpec p := by
  simp only [divisorTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  refine ⟨hc.1, ?_⟩
  intro d hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  by_cases hn : d = p
  · exact Or.inr hn
  exfalso
  obtain ⟨e, he⟩ := hd
  have hdpos : 2 ≤ d := by
    by_cases hz : d = 0
    · simp [hz] at he; omega
    · omega
  have hepos : 2 ≤ e := by
    by_cases hz : e = 0
    · simp [hz] at he; omega
    by_cases ho : e = 1
    · simp [ho] at he; omega
    omega
  let m := min d e
  have hm : 2 ≤ m := Nat.le_min.mpr ⟨hdpos, hepos⟩
  have hsq : m*m ≤ p := by
    rw [he]
    exact Nat.mul_le_mul (Nat.min_le_left ..) (Nat.min_le_right ..)
  have hmle : m ≤ bound := by
    by_cases h : m ≤ bound
    · exact h
    · have hh : bound+1 ≤ m := by omega
      have hs := Nat.mul_le_mul hh hh
      omega
  have hdm : m ∣ p := by
    rcases Nat.le_total d e with h | h
    · rw [show m = d from Nat.min_eq_left h]
      exact ⟨e, he⟩
    · rw [show m = e from Nat.min_eq_right h, he]
      exact Nat.dvd_mul_left e d
  have hm_mem : m ∈ List.range' 2 (bound-1) :=
    List.mem_range'.mpr ⟨m-2, by omega, by simp; omega⟩
  have hr := hc.2 m hm_mem
  simp [Nat.mod_eq_zero_of_dvd hdm, show ¬m*m > p by omega] at hr

theorem prime_dvd_mul_right_of_lt {p a b : Nat} (hp : PrimeSpec p)
    (ha : 0 < a) (hlt : a < p) (h : p ∣ a*b) : p ∣ b := by
  have hgcd : p.gcd a = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_left p a) with hg | hg
    · exact hg
    · have hpa : p ∣ a := hg ▸ Nat.gcd_dvd_right p a
      exact False.elim (by have := Nat.le_of_dvd ha hpa; omega)
  have hg := Nat.dvd_gcd (Nat.dvd_mul_right p b) h
  simpa [Nat.gcd_mul_right, hgcd] using hg

theorem prime_dvd_of_dvd_square_difference {p i j : Nat} (hp : PrimeSpec p)
    (hj : j < i) (hi : i+j < p) : ¬ p ∣ i*i-j*j := by
  intro h
  have hprod : (i-j)*(i+j) = i*i-j*j := by
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm j i]
    omega
  rw [← hprod] at h
  have h2 := prime_dvd_mul_right_of_lt hp (a := i-j) (b := i+j) (by omega) (by omega) h
  have := Nat.le_of_dvd (show 0 < i+j by omega) h2
  omega

theorem congruence_implies_dvd_difference {i j m : Nat} (h : i % m = j % m) :
    m ∣ i-j := by
  refine ⟨i/m-j/m, ?_⟩
  rw [Nat.mul_sub]
  have hi := Nat.mod_add_div i m
  have hj := Nat.mod_add_div j m
  omega
/-- The compact witness separates all square residues, not just a sampled list. -/
theorem compact_squares_separate {i j : Nat} (_hj : 1 ≤ j) (h : j < i)
    (hi : i ≤ 1485607537) :
    i*i % fib 65 ≠ j*j % fib 65 := by
  intro hcong
  have hprime : PrimeSpec 14736206161 := trial_sound (bound := 121392) (by native_decide) (by decide)
  have hpm : 14736206161 ∣ fib 65 := by
    refine ⟨5*233, ?_⟩
    native_decide
  exact prime_dvd_of_dvd_square_difference hprime h (by omega)
    (Nat.dvd_trans hpm (congruence_implies_dvd_difference hcong))

def smallDivisors : List Nat :=
  [2,13,5,2,3,953,2,5,3,2,59,353,2,4513,557,2,3,5]

theorem exact_small_divisors :
    ((List.range' 48 18).zip smallDivisors).all
      (fun (i,d) => 1 < d && d < fib i && fib i % d = 0) = true := by native_decide

theorem fib_le_succ (n : Nat) : fib n ≤ fib (n+1) := by
  change (fibAux n).1 ≤ (fibAux n).2
  induction n with
  | zero => decide
  | succ n ih => simp [fibAux]

theorem fib_monotone {i j : Nat} (h : i ≤ j) : fib i ≤ fib j := by
  induction j with
  | zero =>
    have : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (fib_le_succ j)

theorem no_prime_between_threshold_and_witness (i : Nat)
    (hl : 2*1485607537-1 < fib i) (hu : fib i ≤ fib 65) :
    ¬ PrimeSpec (fib i) := by
  have h47 : fib 47 = 2*1485607537-1 := by native_decide
  have h66 : fib 65 < fib 66 := by native_decide
  have hlo : 48 ≤ i := by
    by_cases h : 48 ≤ i
    · exact h
    · have hmono := fib_monotone (show i ≤ 47 by omega)
      omega
  have hhi : i < 66 := by
    by_cases h : i < 66
    · exact h
    · have hmono := fib_monotone (show 66 ≤ i by omega)
      omega
  have hfinite : (List.range' 48 18).all
      (fun j => let d := smallDivisors[j - 48]!; 1 < d && d < fib j && fib j % d = 0) = true := by
    native_decide
  have hmem : i ∈ List.range' 48 18 :=
    List.mem_range'.mpr ⟨i-48, by omega, by simp; omega⟩
  have hd := List.all_eq_true.mp hfinite i hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  intro hp
  rcases hp.2 _ (Nat.dvd_of_mod_eq_zero hd.2) with h | h
  · omega
  · omega

/-- The minimum separating Fibonacci number cannot be the first eligible
    Fibonacci prime: a separating term is available below every eligible prime. -/
theorem fibonacci_discriminator_counterexample :
    ∃ n i : Nat, 17 < n ∧
      (∀ j k : Nat, 1 ≤ k → k < j → j ≤ n →
        j*j % fib i ≠ k*k % fib i) ∧
      (∀ a : Nat, 2*n-1 < fib a → PrimeSpec (fib a) → fib i < fib a) := by
  refine ⟨1485607537, 65, by decide, ?_, ?_⟩
  · exact fun _ _ h₁ h₂ h₃ => compact_squares_separate h₁ h₂ h₃
  · intro a htail hp
    by_cases h : fib 65 < fib a
    · exact h
    · exact False.elim (no_prime_between_threshold_and_witness a htail (by omega) hp)

#print axioms fibonacci_discriminator_counterexample
