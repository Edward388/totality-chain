/-
  bsd/PropO.lean — BSD goal T39F-E1c-4 (the case Z = 0, after bsd/CubeZero): every vector [0 : Y : 0] is
  proportional to O = [0 : 1 : 0] (PropK of stmt/bsdf/Sha), so a point of E with Z = 0 is O.
    off_one, is_one   outside the middle slot both [0, Y, 0] and O have entry []
    prop_O      the statement
  Lean 4 core plus bsd/PropScale. Proofs by hand.
-/
import bsd.PropScale

namespace PropO
open LibRat Open.RQ Open.BSDF Contrib.Edward388.T39FE3 KPoly KRed KRem KRing PropScale

theorem off_one (Y o : QP) : ∀ i : Nat, (i = 1 → False) →
    nthD [[], Y, []] i [] = [] ∧ nthD [[], o, []] i [] = []
  | 0, _ => ⟨rfl, rfl⟩
  | 1, h => (h rfl).elim
  | 2, _ => ⟨rfl, rfl⟩
  | _ + 3, _ => ⟨rfl, rfl⟩

theorem is_one : ∀ i : Nat, i = 1 ∨ (i = 1 → False)
  | 0 => Or.inr (fun h => Nat.noConfusion h)
  | 1 => Or.inl rfl
  | _ + 2 => Or.inr (fun h => Nat.noConfusion (Nat.succ.inj h))

/-- **[0 : Y : 0] is the point O.** -/
theorem prop_O (g : QP) (n : Nat) (hg : g.length = n + 1) (hg1 : coef g n = oneQ) (Y : QP) :
    PropK g [[], Y, []] (OK g) := by
  intro i j
  show kmul g (nthD [[], Y, []] i []) (nthD [[], kone g, []] j [])
    = kmul g (nthD [[], Y, []] j []) (nthD [[], kone g, []] i [])
  cases is_one i with
  | inl hi =>
    cases is_one j with
    | inl hj => rw [hi, hj]
    | inr hj =>
      obtain ⟨a, b⟩ := off_one Y (kone g) j hj
      rw [a, b, nil_kmul g n hg hg1, kmul_comm g n hg hg1, nil_kmul g n hg hg1]
  | inr hi =>
    obtain ⟨a, b⟩ := off_one Y (kone g) i hi
    rw [a, b, nil_kmul g n hg hg1, kmul_comm g n hg hg1 (nthD [[], Y, []] j []) [], nil_kmul g n hg hg1]

end PropO

#print axioms PropO.off_one
#print axioms PropO.is_one
#print axioms PropO.prop_O
