import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
set_option maxHeartbeats 1500000

namespace PrimeRotation

def width (n : ℕ) := Nat.log 10 n + 1
def base (n : ℕ) := 10^(width n/2)
def rotate (n : ℕ) :=
  let B := base n
  if width n%2=0 then (n%B)*B+n/B
  else (10*(n%B)+(n/B)%10)*B+(n/B)/10
def T (n : ℕ) := n+rotate n

lemma lo {n : ℕ} (hn : 0<n) : 10^(width n-1) ≤ n := by
  simpa [width] using Nat.pow_log_le_self 10 (Nat.ne_of_gt hn)
lemma hi (n : ℕ) : n < 10^width n := Nat.lt_pow_succ_log_self (by decide) n
lemma bp (n : ℕ) : 0<base n := by unfold base; positivity
lemma width_pos (n : ℕ) : 0<width n := by simp [width]
lemma width_mono : Monotone width := by intro a b hab; exact Nat.add_le_add_right (Nat.log_mono_right hab) 1

lemma evenpow (n : ℕ) (h : width n%2=0) : 10^width n = base n*base n := by
  unfold base
  have he : width n = width n/2 + width n/2 := by omega
  exact (congrArg (fun d : ℕ => 10^d) he).trans (Nat.pow_add ..)
lemma oddpow (n : ℕ) (h : width n%2=1) : 10^width n = 10*(base n*base n) := by
  unfold base
  have he : width n = 1+(width n/2 + width n/2) := by omega
  rw [congrArg (fun d : ℕ => 10^d) he, Nat.pow_add 10 1 _, Nat.pow_add]

lemma odd_formula (n : ℕ) (h : width n%2=1) :
    T n = (10*((n/base n)/10 + n%base n)+2*((n/base n)%10))*base n +
      ((n/base n)/10+n%base n) := by
  let B := base n
  let A := (n/B)/10
  let C := n%B
  let m := (n/B)%10
  have h1 : B*(n/B)+C=n := Nat.div_add_mod n B
  have h2 : 10*A+m=n/B := Nat.div_add_mod (n/B) 10
  have h3 : n=(10*A+m)*B+C := by rw [h2, Nat.mul_comm]; exact h1.symm
  have ho : rotate n=(10*C+m)*B+A := by
    unfold rotate
    rw [if_neg (by omega : width n%2 ≠ 0)]
  unfold T
  rw [ho]
  change n+((10*C+m)*B+A)=(10*(A+C)+2*m)*B+(A+C)
  rw [h3]
  ring

lemma even_formula (n : ℕ) (h : width n%2=0) :
    T n = (n/base n+n%base n)*(base n+1) := by
  let B := base n
  let A := n/B
  let C := n%B
  have he : B*A+C=n := Nat.div_add_mod n B
  have hr : rotate n=C*B+A := by unfold rotate; rw [if_pos h]
  unfold T
  rw [hr]
  change n+(C*B+A)=(A+C)*(B+1)
  rw [←he]
  ring

lemma rotbound (n : ℕ) : rotate n < 10^width n := by
  let B := base n
  let A := n/B
  let C := n%B
  have hC : C < B := Nat.mod_lt _ (bp n)
  by_cases h : width n%2=0
  · have hn : n<B*B := (evenpow n h) ▸ hi n
    have hA : A<B := (Nat.div_lt_iff_lt_mul (bp n)).2 hn
    rw [evenpow n h]
    unfold rotate
    rw [if_pos h]
    change C*B+A<B*B
    have hcb : (C+1)*B≤B*B := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · have h' : width n%2=1 := by omega
    have hn : n<10*(B*B) := (oddpow n h') ▸ hi n
    have hA : A/10<B := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<10)).2
      change n/B < B*10
      apply (Nat.div_lt_iff_lt_mul (bp n)).2
      nlinarith
    have hm : A%10<10 := Nat.mod_lt _ (by decide)
    rw [oddpow n h']
    unfold rotate
    rw [if_neg h]
    change (10*C+A%10)*B+A/10 < 10*(B*B)
    have hh : (10*C+A%10+1)*B ≤ 10*B*B := Nat.mul_le_mul_right _ (by omega)
    nlinarith

lemma step_width (n : ℕ) (hn : 0<n) : width n ≤ width (T n) ∧ width (T n) ≤ width n+1 := by
  have hle : n ≤ T n := Nat.le_add_right _ _
  refine ⟨width_mono hle, ?_⟩
  have hu : T n<10^(width n+1) := by
    unfold T
    rw [Nat.pow_succ]
    have hr := rotbound n
    have hs := hi n
    omega
  have hv := Nat.log_lt_of_lt_pow (b:=10) (Nat.ne_of_gt (lt_of_lt_of_le hn hle)) hu
  unfold width at *
  omega

lemma no_prime_prod (a b : ℕ) (ha : 1<a) (hb : 1<b) : ¬ (a*b).Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).1 (show a∣a*b from ⟨b,rfl⟩) with h | h
  · omega
  · have he : a*1=a*b := by simpa using h
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0<a) he
    omega

lemma high_prop {n : ℕ} (hn : n.Prime) (ht : (T n).Prime) :
    width n%2=1 ∧ 3≤width n := by
  let B := base n
  have hpos := width_pos n
  have hn0 := hn.pos
  by_cases h : width n%2=0
  · exfalso
    have h1 : 0<width n/2 := by omega
    have hB : 10≤B := Nat.le_pow h1
    have hnB : B ≤ n := by
      apply le_trans _ (lo hn0)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [even_formula n h] at ht
    change ((n/B+n%B)*(B+1)).Prime at ht
    have hAb : 1≤n/B := Nat.div_pos hnB (by omega)
    by_cases hd : 1<n/B+n%B
    · exact no_prime_prod _ _ hd (by omega) ht
    have hA : n/B=1 := by omega
    have hC : n%B=0 := by omega
    have heq : n=B := by simpa [hA,hC] using (Nat.div_add_mod n B).symm
    have hP : B=10*10^(width n/2-1) := by
      change 10^(width n/2)=_
      have hh : width n/2 = 1+(width n/2-1) := by omega
      exact (congrArg (fun d : ℕ => 10^d) hh).trans (Nat.pow_add 10 1 _)
    rw [heq,hP] at hn
    have hco : 10*10^(width n/2-1)=2*(5*10^(width n/2-1)) := by ring
    rw [hco] at hn
    have hpp : 0<10^(width n/2-1) := by positivity
    exact no_prime_prod _ _ (by decide) (by omega) hn
  · have ho : width n%2=1 := by omega
    refine ⟨ho, ?_⟩
    by_contra! hsmall
    have hw : width n=1 := by omega
    have hb : base n=1 := by simp [base,hw]
    have hr : rotate n=n := by
      unfold rotate
      rw [if_neg h, hb]
      have hlt : n<10 := by simpa [hw] using hi n
      simp [Nat.div_one, Nat.mod_one, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
    have ht' : T n=2*n := by unfold T; rw [hr]; omega
    rw [ht'] at ht
    exact no_prime_prod _ _ (by decide) hn.one_lt ht


def mid (n : ℕ) := (n / base n) % 10
def outside (n : ℕ) := ((n / base n)/10) + n%base n

lemma base_even (n : ℕ) (h : 3≤width n) : base n % 2=0 := by
  have he : width n/2 = (width n/2-1)+1 := by omega
  unfold base
  rw [congrArg (fun d : ℕ => 10^d) he, Nat.pow_succ, Nat.mul_mod]
  simp

lemma step_blocks (n : ℕ) (ho : width n%2=1) (hs : width (T n)=width n) :
    mid (T n) = (2*mid n)%10 ∧
    outside (T n) = 2*outside n+(2*mid n)/10 := by
  let B := base n
  let t := outside n
  let m := mid n
  have hBnext : base (T n)=B := by simp [base,hs,B]
  have hB := bp n
  have hmain : T n=(10*t+2*m)*B+t := odd_formula n ho
  have hu : T n < 10*(B*B) := by rw [← show 10^width n =10*(B*B) from oddpow n ho,←hs]; exact hi (T n)
  have ht : t<B := by
    by_contra! ht
    have hh : 10*B*B ≤ 10*t*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
    nlinarith
  have hdiv : T n / B = 10*t+2*m := by
    rw [hmain, Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hmod : T n % B = t := by
    rw [hmain, Nat.add_comm, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero, Nat.mod_mod]
    exact Nat.mod_eq_of_lt ht
  unfold mid outside
  rw [hBnext,hdiv,hmod]
  change (10*t+2*m)%10 = (2*m)%10 ∧
    (10*t+2*m)/10+t = 2*t+2*m/10
  constructor
  · omega
  · omega

lemma prime_odd {n : ℕ} (hp : n.Prime) (h2 : 2<n) : n%2=1 := by
  by_contra! h
  have hz : n%2=0 := by omega
  have hh : 2*(n/2)=n := by simpa [hz] using Nat.div_add_mod n 2
  have hv : 1<n/2 := by omega
  exact no_prime_prod 2 (n/2) (by decide) hv (hh.symm ▸ hp)

lemma high_middle (n : ℕ) (h : width n%2=1) (hw : 3≤width n)
    (hs : width (T n)=width n) (hp : (T (T n)).Prime) : 5≤mid n := by
  have hwn : 3 ≤ width (T n) := hs.symm ▸ hw
  have hn : 0 < n := by
    by_contra! hn
    have h0 : n=0 := by omega
    subst n
    simp [width] at hw
  have hh := step_blocks n h hs
  have htn : width (T n)%2=1 := by omega
  have hu : T (T n) = (10*outside (T n)+2*mid (T n))*base (T n)+outside (T n) := odd_formula (T n) htn
  have hB := base_even (T n) hwn
  have ht : 0 < T n := lt_of_lt_of_le hn (Nat.le_add_right ..)
  have hx := lo ht
  have hy : 10^2 ≤ 10^(width (T n)-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hnZ : T n≤T (T n) := Nat.le_add_right _ _
  have hz : 2<T (T n) := by omega
  have hm := prime_odd hp hz
  rw [hu, Nat.add_mod, Nat.mul_mod, hB, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod] at hm
  have hmid : mid n<10 := Nat.mod_lt _ (by decide)
  rw [hh.2] at hm
  omega

lemma no_four_high (m : Fin 10) :
    ¬ (5 ≤ m.val ∧ 5 ≤ (2*m.val)%10 ∧ 5 ≤ (2*((2*m.val)%10))%10 ∧
        5 ≤ (2*((2*((2*m.val)%10))%10))%10) := by
  have hp : ∀ m : Fin 10,
    ¬ (5 ≤ m.val ∧ 5 ≤ (2*m.val)%10 ∧ 5 ≤ (2*((2*m.val)%10))%10 ∧
        5 ≤ (2*((2*((2*m.val)%10))%10))%10) := by decide
  exact hp m

lemma width_constant {n : ℕ} (p : n.Prime) (p1 : (T n).Prime)
    (p2 : (T (T n)).Prime) : width (T n)=width n := by
  have h1 := (high_prop p p1).1
  have h2 := (high_prop p1 p2).1
  obtain ⟨ha,hb⟩ := step_width n p.pos
  omega

theorem no_five_prime_outputs (n : ℕ) (p0 : n.Prime) (p1 : (T n).Prime)
    (p2 : (T (T n)).Prime) (p3 : (T (T (T n))).Prime)
    (p4 : (T (T (T (T n)))).Prime) (p5 : (T (T (T (T (T n))))).Prime) : False := by
  obtain ⟨o0,w0⟩ := high_prop p0 p1
  obtain ⟨o1,w1⟩ := high_prop p1 p2
  obtain ⟨o2,w2⟩ := high_prop p2 p3
  obtain ⟨o3,w3⟩ := high_prop p3 p4
  have s0 := width_constant p0 p1 p2
  have s1 := width_constant p1 p2 p3
  have s2 := width_constant p2 p3 p4
  have s3 := width_constant p3 p4 p5
  have h0 := high_middle n o0 w0 s0 p2
  have h1 := high_middle (T n) o1 w1 s1 p3
  have h2 := high_middle (T (T n)) o2 w2 s2 p4
  have h3 := high_middle (T (T (T n))) o3 w3 s3 p5
  rw [(step_blocks _ o0 s0).1] at h1
  rw [(step_blocks _ o1 s1).1, (step_blocks _ o0 s0).1] at h2
  rw [(step_blocks _ o2 s2).1, (step_blocks _ o1 s1).1,(step_blocks _ o0 s0).1] at h3
  exact no_four_high ⟨mid n, Nat.mod_lt _ (by decide)⟩ ⟨h0,h1,h2,h3⟩

#print axioms no_five_prime_outputs
end PrimeRotation
