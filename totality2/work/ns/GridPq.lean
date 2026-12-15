/-
  ns/GridPq.lean — T37 goal NS-CN1c-9e4d (the Lipschitz hypothesis for the quadratic coordinate field): a coordinate
  function of the form F c = quadF m b l c + k0 (the dual coordinate P'_q of the midpoint field, ns/DualM.dual_mfield,
  is of this form with k0 = − <a, E_q>) changes by at most
    Lq = Σ_i Σ_j (B_ij h ρ + B_ij ρ h) + Σ_i Bl_i h,   ρ = h K,
  between points of the box |c_i| <= ρ at distance <= h (ns/BdLip.quad_lip), so its extension satisfies the
  neighbour bound of ns/GridHP.ext_hP with Lq + 2h.
    qc_lip     the box Lipschitz bound of F
    qc_hP      the neighbour bound of the extended field
  Lean 4 core plus ns/GridHP. Proofs by hand.
-/
import ns.GridHP

namespace GridPq
open LibRat LibRing Kuhn3 GridMap BdLip GridClamp GridNbr GridExt GridHP AcuteSum

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

def Lq (m : Nat) (B : Nat → Nat → Q) (Bl : Nat → Q) (h ρ : Q) : Q :=
  A (sumQ (fun i => sumQ (fun j => A (M (M (B i j) h) ρ) (M (M (B i j) ρ) h)) m) m) (sumQ (fun i => M (Bl i) h) m)

theorem qc_lip (m : Nat) (b : Nat → Nat → Q) (l : Nat → Q) (k0 : Q) (B : Nat → Nat → Q) (Bl : Nat → Q) (h ρ : Q)
    (hb : ∀ i j, i < m → j < m → Bd (b i j) (B i j)) (hl : ∀ i, i < m → Bd (l i) (Bl i))
    (c d : Nat → Q) (hc : ∀ i, i < m → Bd (c i) ρ) (hd : ∀ i, i < m → Bd (d i) ρ)
    (hδ : ∀ i, i < m → Bd (A (c i) (N (d i))) h) :
    Bd (A (A (quadF m b l c) k0) (N (A (quadF m b l d) k0))) (Lq m B Bl h ρ) := by
  have q := quad_lip m b l c d B Bl ρ h hb hl hc hd hδ
  have e : A (A (quadF m b l c) k0) (N (A (quadF m b l d) k0)) = A (quadF m b l c) (N (quadF m b l d)) := by
    lib_ring
  rw [e]
  exact q

/-- **The neighbour bound for the extended quadratic coordinate field.** -/
theorem qc_hP (m : Nat) (b : Nat → Nat → Q) (l : Nat → Q) (k0 : Q) (B : Nat → Nat → Q) (Bl : Nat → Q) (h : Q)
    (K : Nat) (hh : ratPos.nn h)
    (hb : ∀ i j, i < m → j < m → Bd (b i j) (B i j)) (hl : ∀ i, i < m → Bd (l i) (Bl i))
    (v w : List Nat) (hn : ∀ q, q < m → atN v q ≤ atN w q + 1 ∧ atN w q ≤ atN v q + 1) (q : Nat) (hq : q < m) :
    Bd (A (Pext (fun c => A (quadF m b l c) k0) h K v q) (N (Pext (fun c => A (quadF m b l c) k0) h K w q)))
      (A (Lq m B Bl h (M h (castN ratR K))) (A h h)) :=
  ext_hP m (fun c => A (quadF m b l c) k0) h (Lq m B Bl h (M h (castN ratR K))) K hh
    (fun c d hc hd hδ => qc_lip m b l k0 B Bl h (M h (castN ratR K)) hb hl c d hc hd hδ) v w hn q hq

end GridPq

#print axioms GridPq.Lq
#print axioms GridPq.qc_lip
#print axioms GridPq.qc_hP
