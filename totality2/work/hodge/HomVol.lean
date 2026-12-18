/-
  hodge/HomVol.lean — HODGE goal HC-R2a-2 (the Fubini–Study form is homogeneous): every term of volForm N m
  (stmt/hodgef/Alg) satisfies the homogeneity of stmt/hodgef/Basic.Homogeneous: for l nonzero,
      coef (l z) = (1/l)^|I| conj(1/l)^|J| coef z,
  since the entries scale by |l|^(-2) (hodge/HomFS), the m x m determinant by |l|^(-2m) (hodge/DetScale),
  (1/l) conj(1/l) = |l|^(-2), and |I| = |J| = m.
    mul4, gpow_mul, ginv_conj            the scalar factor
    sq_zero, norm_ne                     |l|^2 is nonzero for nonzero l
    subsets_len                          index lists of subsets m b have length m
    rows_scale                           the matrix of entries at l z
    vol_hom                              the statement
  Lean 4 core plus hodge/HomFS, hodge/DetScale, hodge/VolCanon. Proofs by hand.
-/
import hodge.HomFS
import hodge.DetScale
import hodge.VolCanon
import ns.RatModel

namespace HomVol
open Open.HodgeF LibRat Open.RQ LibRing SubsetsIncr

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

theorem mul4 (P a U b : GQ) : gmul (gmul P a) (gmul U b) = gmul (gmul P U) (gmul a b) := by
  cases P with
  | mk P1 P2 =>
  cases a with
  | mk a1 a2 =>
  cases U with
  | mk U1 U2 =>
  cases b with
  | mk b1 b2 =>
  have e1 : (A (M (A (M P1 a1) (N (M P2 a2))) (A (M U1 b1) (N (M U2 b2)))) (N (M (A (M P1 a2) (M P2 a1)) (A (M U1 b2) (M U2 b1))))) = (A (M (A (M P1 U1) (N (M P2 U2))) (A (M a1 b1) (N (M a2 b2)))) (N (M (A (M P1 U2) (M P2 U1)) (A (M a1 b2) (M a2 b1))))) := by lib_ring
  have e2 : (A (M (A (M P1 a1) (N (M P2 a2))) (A (M U1 b2) (M U2 b1))) (M (A (M P1 a2) (M P2 a1)) (A (M U1 b1) (N (M U2 b2))))) = (A (M (A (M P1 U1) (N (M P2 U2))) (A (M a1 b2) (M a2 b1))) (M (A (M P1 U2) (M P2 U1)) (A (M a1 b1) (N (M a2 b2))))) := by lib_ring
  show ((A (M (A (M P1 a1) (N (M P2 a2))) (A (M U1 b1) (N (M U2 b2)))) (N (M (A (M P1 a2) (M P2 a1)) (A (M U1 b2) (M U2 b1))))), (A (M (A (M P1 a1) (N (M P2 a2))) (A (M U1 b2) (M U2 b1))) (M (A (M P1 a2) (M P2 a1)) (A (M U1 b1) (N (M U2 b2)))))) = ((A (M (A (M P1 U1) (N (M P2 U2))) (A (M a1 b1) (N (M a2 b2)))) (N (M (A (M P1 U2) (M P2 U1)) (A (M a1 b2) (M a2 b1))))), (A (M (A (M P1 U1) (N (M P2 U2))) (A (M a1 b2) (M a2 b1))) (M (A (M P1 U2) (M P2 U1)) (A (M a1 b1) (N (M a2 b2))))))
  rw [e1, e2]

theorem gpow_mul (a b : GQ) : ∀ m : Nat, gmul (gpow a m) (gpow b m) = gpow (gmul a b) m
  | 0 => DetScale.gone_mul gone
  | m + 1 => by
    show gmul (gmul (gpow a m) a) (gmul (gpow b m) b) = gmul (gpow (gmul a b) m) (gmul a b)
    rw [mul4, gpow_mul a b m]

theorem ginv_conj (l1 l2 : Q) (h : M (gnorm2 (l1, l2)) (invQ (gnorm2 (l1, l2))) = ratR.one) :
    gmul (ginv (l1, l2)) (gconj (ginv (l1, l2))) = (invQ (gnorm2 (l1, l2)), zeroQ) := by
  show (A (M (M l1 (invQ (gnorm2 (l1, l2)))) (M l1 (invQ (gnorm2 (l1, l2)))))
        (N (M (N (M l2 (invQ (gnorm2 (l1, l2))))) (N (N (M l2 (invQ (gnorm2 (l1, l2)))))))),
      A (M (M l1 (invQ (gnorm2 (l1, l2)))) (N (N (M l2 (invQ (gnorm2 (l1, l2)))))))
        (M (N (M l2 (invQ (gnorm2 (l1, l2))))) (M l1 (invQ (gnorm2 (l1, l2))))))
    = (invQ (gnorm2 (l1, l2)), ratR.zero)
  generalize invQ (gnorm2 (l1, l2)) = ir at h ⊢
  have e1 : A (M (M l1 ir) (M l1 ir)) (N (M (N (M l2 ir)) (N (N (M l2 ir))))) = ir := calc
      _ = M (M (A (M l1 l1) (M l2 l2)) ir) ir := by lib_ring
      _ = ir := by
        have h' : M (A (M l1 l1) (M l2 l2)) ir = ratR.one := h
        rw [h']
        lib_ring
  have e2 : A (M (M l1 ir) (N (N (M l2 ir)))) (M (N (M l2 ir)) (M l1 ir)) = ratR.zero := by lib_ring
  show (A (M (M l1 ir) (M l1 ir)) (N (M (N (M l2 ir)) (N (N (M l2 ir))))),
      A (M (M l1 ir) (N (N (M l2 ir)))) (M (N (M l2 ir)) (M l1 ir))) = (ir, ratR.zero)
  rw [e1, e2]

theorem sq_zero (x : Q) (h : M x x = ratR.zero) : x = ratR.zero :=
  match rat_noZD x x h with
  | Or.inl e => e
  | Or.inr e => e

/-- **|l|^2 is nonzero for nonzero l.** -/
theorem norm_ne (l : GQ) (hl : l ≠ gzero) : gnorm2 l ≠ zeroQ := fun e => by
  cases l with
  | mk l1 l2 =>
  have e' : A (M l1 l1) (M l2 l2) = ratR.zero := e
  have h1 : M l1 l1 = ratR.zero :=
    DyadicSmallGlobal.nn_sum_zero ratR RatModel.ratOrd _ _ (ratPos.nn_sq l1) (ratPos.nn_sq l2) e'
  have h2 : M l2 l2 = ratR.zero := by
    rw [h1] at e'
    calc M l2 l2 = A ratR.zero (M l2 l2) := by lib_ring
      _ = ratR.zero := e'
  exact hl (by rw [sq_zero l1 h1, sq_zero l2 h2]; rfl)

theorem len_snoc (b : Nat) : ∀ l : List Nat, (l ++ [b]).length = l.length + 1
  | [] => rfl
  | _ :: l => by
    show (l ++ [b]).length + 1 = l.length + 1 + 1
    rw [len_snoc b l]

/-- **Index lists of subsets m b have length m.** -/
theorem subsets_len : ∀ (m b : Nat) (l : List Nat), l ∈ subsets m b → l.length = m
  | 0, 0, l, h => by
    have h0 : l ∈ ([[]] : List (List Nat)) := h
    cases h0 with
    | head _ => rfl
    | tail _ h' => nomatch h'
  | 0, _ + 1, l, h => by
    have h0 : l ∈ ([[]] : List (List Nat)) := h
    cases h0 with
    | head _ => rfl
    | tail _ h' => nomatch h'
  | _ + 1, 0, l, h => by
    have h0 : l ∈ ([] : List (List Nat)) := h
    exact nomatch h0
  | m + 1, b + 1, l, h => by
    cases mem_app_or _ _ h with
    | inl h1 => exact subsets_len (m + 1) b l h1
    | inr h2 =>
      obtain ⟨l0, h0, e⟩ := mem_map_ex _ _ h2
      rw [e, len_snoc, subsets_len m b l0 h0]

theorem row_scale (c : GQ) (z : List GQ) (l : GQ) (hl : gnorm2 l ≠ zeroQ) (j : Nat) : ∀ J : List Nat,
    J.map (fun k => hFS (gscale z l) j k) = (J.map (fun k => hFS z j k)).map (gmul (invQ (gnorm2 l), zeroQ))
  | [] => rfl
  | k :: J => by
    show hFS (gscale z l) j k :: J.map (fun k => hFS (gscale z l) j k)
      = gmul (invQ (gnorm2 l), zeroQ) (hFS z j k) :: (J.map (fun k => hFS z j k)).map _
    rw [HomFS.hfs_scale l hl z j k, row_scale c z l hl j J]

theorem rows_scale (z : List GQ) (l : GQ) (hl : gnorm2 l ≠ zeroQ) (J : List Nat) : ∀ I : List Nat,
    I.map (fun j => J.map (fun k => hFS (gscale z l) j k))
      = (I.map (fun j => J.map (fun k => hFS z j k))).map (fun r => r.map (gmul (invQ (gnorm2 l), zeroQ)))
  | [] => rfl
  | j :: I => by
    show J.map (fun k => hFS (gscale z l) j k) :: I.map (fun j => J.map (fun k => hFS (gscale z l) j k))
      = (J.map (fun k => hFS z j k)).map _ :: (I.map (fun j => J.map (fun k => hFS z j k))).map _
    rw [row_scale gzero z l hl j J, rows_scale z l hl J I]

/-- **The Fubini–Study form is homogeneous.** -/
theorem vol_hom (Nd m : Nat) : Homogeneous Nd (volForm Nd m) := by
  intro τ hτ z l _ hl0
  have hl := norm_ne l hl0
  cases VolCanon.fold_mem _ (subsets m (Nd + 1)) [] τ hτ with
  | inl h => exact nomatch h
  | inr h =>
    obtain ⟨I, hI, hτI⟩ := h
    obtain ⟨J, hJ, e⟩ := mem_map_ex _ _ hτI
    rw [e]
    show gdet m (I.map (fun j => J.map (fun k => hFS (gscale z l) j k)))
      = gmul (gmul (gpow (ginv l) I.length) (gpow (gconj (ginv l)) J.length))
          (gdet m (I.map (fun j => J.map (fun k => hFS z j k))))
    rw [subsets_len m (Nd + 1) I hI, subsets_len m (Nd + 1) J hJ, rows_scale z l hl J I,
      DetScale.det_scale _ m _ ((DetScale.len_map _ I).trans (subsets_len m (Nd + 1) I hI)), gpow_mul]
    cases l with
    | mk l1 l2 =>
    rw [ginv_conj l1 l2 (mul_invQ _ hl)]

end HomVol

#print axioms HomVol.mul4
#print axioms HomVol.gpow_mul
#print axioms HomVol.ginv_conj
#print axioms HomVol.sq_zero
#print axioms HomVol.norm_ne
#print axioms HomVol.len_snoc
#print axioms HomVol.subsets_len
#print axioms HomVol.row_scale
#print axioms HomVol.rows_scale
#print axioms HomVol.vol_hom
