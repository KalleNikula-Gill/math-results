import HookTables
namespace CrimSix.Hook
open Letter
set_option warningAsError true
/-- Normal mex = 0. -/
def NormalZero (w : Word) : Prop := ∀ v, (h : Move w v) → ¬NormalZero v
termination_by w.length
decreasing_by exact move_len h
/-- Misère mex = 1: terminal, or an option of value 0; no option of value 1. -/
def MisereOne (w : Word) : Prop :=
  (form (norm w) = 0 ∨ ∃ v, Move w v ∧ Losing v) ∧ ∀ v, (h : Move w v) → ¬MisereOne v
termination_by w.length
decreasing_by exact move_len h

theorem form_zero_iff (w : Word) : form w = 0 ↔ w = [] := by
 cases w with
 | nil => simp [form]
 | cons b w =>
   cases b <;> by_cases h : form w = 0 <;> by_cases j : form w = 3 <;> simp [form,formStep,h,j]

theorem hookSteps (w : Word) (hb : Bad w = false) :
 (∀ v, Move w v → Bad v = false) ∧
 (One w = true ↔ (form (norm w) = 0 ∨ ∃ v, Move w v ∧ Zero v = true) ∧ ¬∃ v, Move w v ∧ One v = true) ∧
 (Zero w = true ↔ form (norm w) = 2 ∧ ¬∃ v, Move w v ∧ Zero v = true) ∧
 (Normal w = true ↔ ¬∃ v, Move w v ∧ Normal v = true) := by
 let u := norm w
 have hf := norm_fmt w
 have bad := eqBad u
 have h := localCert (track u)
 rw [trackedFmt,bad.1,normBad] at h
 obtain ⟨hd,h1,h0,hn⟩ := h hf hb
 have dneg : ¬ bits (dBad (track u)) (0 : Fin 5) = true := by simp [hd]
 rw [bad.2] at dneg
 rw [(eqOne u).1,normOne,(eqZero u).2,(eqOne u).2] at h1
 rw [(eqZero u).1,normZero,(eqZero u).2] at h0
 rw [(eqNormal u).1,normNormal,(eqNormal u).2] at hn
 refine ⟨?_,h1,h0,hn⟩
 intro v hm
 cases he : Bad v with
 | false => rfl
 | true => exact False.elim (dneg ⟨v,hm,he⟩)

theorem hook_classification (w : Word) (hb : Bad w = false) :
 (MisereOne w ↔ One w = true) ∧ (Losing w ↔ Zero w = true) ∧ (NormalZero w ↔ Normal w = true) := by
 induction hx : w.length using Nat.strongRecOn generalizing w with
 | ind n ih =>
   obtain ⟨closed,h1,h0,hn⟩ := hookSteps w hb
   have step {v} (h : Move w v) := ih v.length (hx ▸ move_len h) v (closed v h) rfl
   have z : (∃ v, Move w v ∧ Losing v) ↔ ∃ v, Move w v ∧ Zero v = true := by
     constructor
     · rintro ⟨v,h,hv⟩; exact ⟨v,h,(step h).2.1.mp hv⟩
     · rintro ⟨v,h,hv⟩; exact ⟨v,h,(step h).2.1.mpr hv⟩
   rw [MisereOne.eq_def w,Losing.eq_def w,NormalZero.eq_def w,h1,h0,hn,z]
   refine ⟨and_congr_right (fun _ => ?_),and_congr_right (fun _ => ?_),?_⟩
   all_goals
     constructor
     · intro h ⟨v,hm,hv⟩
       first | exact h v hm ((step hm).1.mpr hv) | exact h v hm ((step hm).2.1.mpr hv) | exact h v hm ((step hm).2.2.mpr hv)
     · intro h v hm hv
       apply h
       first | exact ⟨v,hm,(step hm).1.mp hv⟩ | exact ⟨v,hm,(step hm).2.1.mp hv⟩ | exact ⟨v,hm,(step hm).2.2.mp hv⟩

def hook (a b : Nat) : Word := [H] ++ List.replicate a V ++ List.replicate b H ++ [V]
theorem run_append {n} (t : DFA n) (q : Fin n) (u v : Word) :
 run t q (u++v) = run t (run t q u) v := by
 induction u generalizing q with
 | nil => rfl
 | cons b u ih => exact ih _
theorem rep_odd {n} (t : DFA n) (q : Fin n) (b : Letter)
 (h : t (t (t q b) b) b = t q b) (i : Nat) :
 run t q (List.replicate (2*i+1) b) = t q b := by
 induction i with
 | zero => rfl
 | succ i ih =>
   rw [show 2*(i+1)+1 = (2*i+1)+2 by omega,←List.replicate_append_replicate,run_append,ih]
   exact h

theorem hook_bits (i j : Nat) : Bad (hook (2*i+1) (2*j+1)) = false ∧
 One (hook (2*i+1) (2*j+1)) = true ∧ Normal (hook (2*i+1) (2*j+1)) = true := by
 simp only [hook,Bad,One,Normal,hit,run_append,run]
 constructor
 · rw [rep_odd _ _ _ (by decide) i,rep_odd _ _ _ (by decide) j]; rfl
 constructor
 · rw [rep_odd _ _ _ (by decide) i,rep_odd _ _ _ (by decide) j]; rfl
 · rw [rep_odd _ _ _ (by decide) i,rep_odd _ _ _ (by decide) j]; rfl

theorem even_by_even_hook (i j : Nat) :
 NormalZero (hook (2*i+1) (2*j+1)) ∧ MisereOne (hook (2*i+1) (2*j+1)) := by
 obtain ⟨hb,hm,hn⟩ := hook_bits i j
 have h := hook_classification _ hb
 exact ⟨h.2.2.mpr hn,h.1.mpr hm⟩
theorem empty_pair : NormalZero [] ∧ MisereOne [] := by
 have h := hook_classification [] (by decide)
 exact ⟨h.2.2.mpr (by decide),h.1.mpr (by decide)⟩

theorem rep_pos_even {n} (t : DFA n) (q : Fin n) (b : Letter)
 (h : t (t (t (t q b) b) b) b = t (t q b) b) (i : Nat) :
 run t q (List.replicate (2*i+2) b) = t (t q b) b := by
 induction i with
 | zero => rfl
 | succ i ih =>
   rw [show 2*(i+1)+2 = (2*i+2)+2 by omega,←List.replicate_append_replicate,run_append,ih]
   exact h
private theorem parity_split (a : Nat) :
 a = 0 ∨ (∃ i, a = 2*i+1) ∨ (∃ i, a = 2*i+2) := by
 by_cases h : a = 0
 · exact Or.inl h
 by_cases e : a % 2 = 1
 · exact Or.inr (Or.inl ⟨a/2,by omega⟩)
 · exact Or.inr (Or.inr ⟨a/2-1,by omega⟩)

theorem all_hook_pairs (a b : Nat) :
 (NormalZero (hook a b) ∧ MisereOne (hook a b)) ↔ a % 2 = 1 ∧ b % 2 = 1 := by
 rcases parity_split a with rfl|⟨i,rfl⟩|⟨i,rfl⟩ <;>
  rcases parity_split b with rfl|⟨j,rfl⟩|⟨j,rfl⟩
 · have hb : Bad (hook 0 0) = false := by
     simp only [hook,Bad,hit,run_append,run,List.replicate_zero]
     rfl
   have ho : One (hook 0 0) = false := by
     simp only [hook,One,hit,run_append,run,List.replicate_zero]
     rfl
   have hs := (hook_classification _ hb).1
   rw [hs,ho]; simp <;> omega
 · have hb : Bad (hook 0 (2*j+1)) = false := by
     simp only [hook,Bad,hit,run_append,run,List.replicate_zero]
     rw [rep_odd _ _ _ (by decide) j]
     rfl
   have ho : One (hook 0 (2*j+1)) = false := by
     simp only [hook,One,hit,run_append,run,List.replicate_zero]
     rw [rep_odd _ _ _ (by decide) j]
     rfl
   have hs := (hook_classification _ hb).1
   rw [hs,ho]; simp <;> omega
 · have hb : Bad (hook 0 (2*j+2)) = false := by
     simp only [hook,Bad,hit,run_append,run,List.replicate_zero]
     rw [rep_pos_even _ _ _ (by decide) j]
     rfl
   have ho : One (hook 0 (2*j+2)) = false := by
     simp only [hook,One,hit,run_append,run,List.replicate_zero]
     rw [rep_pos_even _ _ _ (by decide) j]
     rfl
   have hs := (hook_classification _ hb).1
   rw [hs,ho]; simp <;> omega
 · have hb : Bad (hook (2*i+1) 0) = false := by
     simp only [hook,Bad,hit,run_append,run,List.replicate_zero]
     rw [rep_odd _ _ _ (by decide) i]
     rfl
   have ho : One (hook (2*i+1) 0) = false := by
     simp only [hook,One,hit,run_append,run,List.replicate_zero]
     rw [rep_odd _ _ _ (by decide) i]
     rfl
   have hs := (hook_classification _ hb).1
   rw [hs,ho]; simp <;> omega
 · exact ⟨fun _ => ⟨by omega,by omega⟩,fun _ => even_by_even_hook _ _⟩
 · have hb : Bad (hook (2*i+1) (2*j+2)) = false := by
     simp only [hook,Bad,hit,run_append,run]
     rw [rep_odd _ _ _ (by decide) i]
     rw [rep_pos_even _ _ _ (by decide) j]
     rfl
   have ho : One (hook (2*i+1) (2*j+2)) = false := by
     simp only [hook,One,hit,run_append,run]
     rw [rep_odd _ _ _ (by decide) i]
     rw [rep_pos_even _ _ _ (by decide) j]
     rfl
   have hs := (hook_classification _ hb).1
   rw [hs,ho]; simp <;> omega
 · have hb : Bad (hook (2*i+2) 0) = false := by
     simp only [hook,Bad,hit,run_append,run,List.replicate_zero]
     rw [rep_pos_even _ _ _ (by decide) i]
     rfl
   have ho : One (hook (2*i+2) 0) = false := by
     simp only [hook,One,hit,run_append,run,List.replicate_zero]
     rw [rep_pos_even _ _ _ (by decide) i]
     rfl
   have hs := (hook_classification _ hb).1
   rw [hs,ho]; simp <;> omega
 · have hb : Bad (hook (2*i+2) (2*j+1)) = false := by
     simp only [hook,Bad,hit,run_append,run]
     rw [rep_pos_even _ _ _ (by decide) i]
     rw [rep_odd _ _ _ (by decide) j]
     rfl
   have ho : One (hook (2*i+2) (2*j+1)) = false := by
     simp only [hook,One,hit,run_append,run]
     rw [rep_pos_even _ _ _ (by decide) i]
     rw [rep_odd _ _ _ (by decide) j]
     rfl
   have hs := (hook_classification _ hb).1
   rw [hs,ho]; simp <;> omega
 · have hb : Bad (hook (2*i+2) (2*j+2)) = false := by
     simp only [hook,Bad,hit,run_append,run]
     rw [rep_pos_even _ _ _ (by decide) i]
     rw [rep_pos_even _ _ _ (by decide) j]
     rfl
   have ho : One (hook (2*i+2) (2*j+2)) = false := by
     simp only [hook,One,hit,run_append,run]
     rw [rep_pos_even _ _ _ (by decide) i]
     rw [rep_pos_even _ _ _ (by decide) j]
     rfl
   have hs := (hook_classification _ hb).1
   rw [hs,ho]; simp <;> omega

#print axioms all_hook_pairs
#print axioms hook_classification
#print axioms even_by_even_hook
#print axioms empty_pair
end CrimSix.Hook
