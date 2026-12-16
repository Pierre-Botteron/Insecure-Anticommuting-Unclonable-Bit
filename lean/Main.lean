import Circuit
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin

/-! The 17/32 theorem for the circuit's expanded Born score.
For each of the 2^K ket labels, the bra labels are fixed by the
measurements. The sum in winning is over all ket labels, not a sample.
The operator ring may in particular be a complex matrix algebra. -/
namespace Attack.Circuit
variable {K : ℕ} {A : Type*} [Ring A] [StarRing A]

def selected (G : Fin K → A) (z : Fin K → Bool) (p : Fin K → Bool) :=
  ((List.finRange K).filter (fun j => z j && p j)).map G

noncomputable def winning (G : Fin K → A) (i : Fin K) (s : ℝ) (E : A → ℝ) : ℝ :=
  (∑ z : Fin K → Bool, branchScore E s
      (selected G z (fun j => decide (j < i)))
      (selected G z (fun j => decide (i < j))) (G i) (z i)) / (2:ℝ)^K

theorem seventeen_over_thirty_two
    (G : Fin K → A) (selfadjoint : ∀ j, star (G j) = G j)
    (reflection : ∀ j, G j * G j = 1)
    (anti : ∀ i j, i ≠ j → G i * G j = -(G j * G i))
    (i : Fin K) (s : ℝ) (E : A → ℝ)
    (normal : E 1 = 1) (neg : ∀ a, E (-a) = -E a)
    (eigen : E (G i) = s) (sign : s*s = 1) :
    winning G i s E = 17/32 := by
  have iso (j : Fin K) : Iso (G j) := by unfold Iso; rw [selfadjoint, reflection]
  have ok (z : Fin K → Bool) (p : Fin K → Bool) (no : p i = false) :
      Good (G i) (selected G z p) := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    refine ⟨iso j,anti i j ?_⟩
    intro eq
    subst j
    simp [no] at hj
  have eq := win (Finset.univ : Finset (Fin K → Bool)) (by simp) E s
    (fun z => selected G z (fun j => decide (j < i)))
    (fun z => selected G z (fun j => decide (i < j)))
    (G i) (fun z => z i) (iso i) (reflection i)
    (fun z _ => ok z _ (by simp)) (fun z _ => ok z _ (by simp)) normal neg eigen sign
  simpa [winning,Fintype.card_fun] using eq

#print axioms seventeen_over_thirty_two
end Attack.Circuit
