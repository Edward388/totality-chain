/-
  lang/SimpCup1G — SC_MAP step S4b, piece (c): graded commutativity of the simplicial cup product. For a p-cocycle u
  and a q-cocycle v (δu = 0 on (p+1)-simplices, δv = 0 on (q+1)-simplices), on every σ with |σ| = p + q + 1,
      (u ∪ v)(σ) = (−1)^(pq) (v ∪ u)(σ) + (−1)^(p+q+1) δ(u ∪₁ v)(σ),
  so u ∪ v and (−1)^(pq) v ∪ u differ by a coboundary and agree in cohomology. From lang/SimpCup1C.cup1_cob: the
  terms δu ∪₁ v and u ∪₁ δv vanish because every front piece F_i^q σ (i ≤ p) has p + 2 vertices and every middle
  piece M_i^(q+1) σ (i < p) has q + 2 vertices.
    exists_le, len_front, len_mid, du_zero, dv_zero, sg_comm, graded_comm
  Lean 4 core plus lang/SimpCup1C; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SimpCup1C

namespace SimpCup1G

open DetChain LibSum SimpCup SimpCob SimpCup1 SimpCup1S SimpCup1P SimpCup1T SimpCup1C

/-- i ≤ p gives p = i + r. -/
theorem exists_le {i p : Nat} (h : i ≤ p) : ∃ r, p = i + r :=
  Nat.le.rec (motive := fun m _ => ∃ r, m = i + r) ⟨0, rfl⟩
    (fun _ ih => match ih with
      | ⟨r, e⟩ => ⟨r + 1, congrArg Nat.succ e⟩) h

section
variable {α : Type}

/-- the front piece F_i^q σ has p + 2 vertices (p = i + r). -/
theorem len_front (i q r : Nat) (σ : List α) (hl : σ.length = i + r + q + 1) :
    (front i q σ).length = i + r + 2 := by
  have h1 : i + 1 ≤ σ.length := by
    rw [hl]; exact Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right i r) (Nat.le_add_right (i + r) q))
  have h2 : σ.length = i + q + (r + 1) := hl.trans (by lib_nat)
  show (σ.take (i + 1) ++ σ.drop (i + q)).length = _
  rw [SimpRev.len_app, SimpCup1F.len_take (i + 1) σ h1, SimpCup1E.len_drop (i + q) σ (r + 1) h2]
  lib_nat

/-- the middle piece M_i^(q+1) σ has q + 2 vertices (p = i + 1 + r). -/
theorem len_mid (i q r : Nat) (σ : List α) (hl : σ.length = i + 1 + r + q + 1) :
    (mid i (q + 1) σ).length = q + 2 := by
  have h : q + 1 + 1 ≤ (σ.drop i).length := by
    rw [SimpCup1E.len_drop i σ (r + (q + 1 + 1)) (hl.trans (by lib_nat))]
    exact Nat.le_add_left _ _
  show ((σ.drop i).take (q + 1 + 1)).length = _
  rw [SimpCup1F.len_take (q + 1 + 1) (σ.drop i) h]
end

variable {R : Type} (K : CRing R)

/-- δu ∪₁ v vanishes on σ when u is a cocycle. -/
theorem du_zero (p q : Nat) (u v : List Nat → R) (hu : ∀ τ : List Nat, τ.length = p + 2 → cob K (p + 1) u τ = K.zero)
    (σ : List Nat) (hl : σ.length = p + q + 1) : cup1 K (p + 1) q (cob K (p + 1) u) v σ = K.zero := by
  show K.mul (sg K ((p + 1) * (q + 1))) (sum (toSemi K) (fun i => K.mul (sg K (i * (q + 1)))
    (K.mul (cob K (p + 1) u (front i q σ)) (v (mid i q σ)))) (rng (p + 1))) = K.zero
  rw [sum_ext_lt K (fun i => K.mul (sg K (i * (q + 1))) (K.mul (cob K (p + 1) u (front i q σ)) (v (mid i q σ))))
      (fun _ => K.zero) (p + 1) (fun i hi => by
      cases exists_le (Nat.le_of_lt_succ hi) with
      | intro r e =>
        have hl' : σ.length = i + r + q + 1 := by rw [← e]; exact hl
        have hf : (front i q σ).length = p + 2 := (len_front i q r σ hl').trans (by rw [e])
        show K.mul (sg K (i * (q + 1))) (K.mul (cob K (p + 1) u (front i q σ)) (v (mid i q σ))) = K.zero
        rw [hu _ hf]
        lib_ring)]
  exact (congrArg (K.mul _) (LibSum.sum_zero (toSemi K) _)).trans (mul_zero K _)

/-- u ∪₁ δv vanishes on σ when v is a cocycle. -/
theorem dv_zero (p q : Nat) (u v : List Nat → R) (hv : ∀ τ : List Nat, τ.length = q + 2 → cob K (q + 1) v τ = K.zero)
    (σ : List Nat) (hl : σ.length = p + q + 1) : cup1 K p (q + 1) u (cob K (q + 1) v) σ = K.zero := by
  show K.mul (sg K (p * (q + 1 + 1))) (sum (toSemi K) (fun i => K.mul (sg K (i * (q + 1 + 1)))
    (K.mul (u (front i (q + 1) σ)) (cob K (q + 1) v (mid i (q + 1) σ)))) (rng p)) = K.zero
  rw [sum_ext_lt K (fun i => K.mul (sg K (i * (q + 1 + 1))) (K.mul (u (front i (q + 1) σ)) (cob K (q + 1) v (mid i (q + 1) σ))))
      (fun _ => K.zero) p (fun i hi => by
      cases exists_r hi with
      | intro r e =>
        have hl' : σ.length = i + 1 + r + q + 1 := by rw [← e]; exact hl
        show K.mul (sg K (i * (q + 1 + 1))) (K.mul (u (front i (q + 1) σ)) (cob K (q + 1) v (mid i (q + 1) σ))) = K.zero
        rw [hv _ (len_mid i q r σ hl')]
        lib_ring)]
  exact (congrArg (K.mul _) (LibSum.sum_zero (toSemi K) _)).trans (mul_zero K _)

/-- (−1)^(p+q+1) (−1)^(pq+p+q) = −(−1)^(pq). -/
theorem sg_comm (p q : Nat) : K.mul (sg K (p + q + 1)) (sg K (p * q + p + q)) = K.neg (sg K (p * q)) := by
  rw [← sg_add K (p + q + 1) (p * q + p + q)]
  have e : p + q + 1 + (p * q + p + q) = (p * q + 1) + ((p + q) + (p + q)) := by lib_nat
  rw [e, sg_add K (p * q + 1) ((p + q) + (p + q)), sg_add K (p + q) (p + q), SimpRevCob.sg_sq]
  show K.mul (K.neg (sg K (p * q))) K.one = _
  lib_ring

/-- **graded commutativity of the cup product up to a coboundary**. -/
theorem graded_comm (p q : Nat) (u v : List Nat → R)
    (hu : ∀ τ : List Nat, τ.length = p + 2 → cob K (p + 1) u τ = K.zero)
    (hv : ∀ τ : List Nat, τ.length = q + 2 → cob K (q + 1) v τ = K.zero)
    (σ : List Nat) (hl : σ.length = p + q + 1) :
    cup K p u v σ = K.add (K.mul (sg K (p * q)) (cup K q v u σ))
      (K.mul (sg K (p + q + 1)) (cob K (p + q) (cup1 K p q u v) σ)) := by
  have h := cup1_cob K p q u v σ hl
  rw [du_zero K p q u v hu σ hl, dv_zero K p q u v hv σ hl] at h
  rw [h]
  have f1 := SimpRevCob.sg_sq K (p + q + 1)
  have f2 := sg_comm K p q
  calc cup K p u v σ
      = K.add (K.mul (K.mul (sg K (p + q + 1)) (sg K (p + q + 1))) (cup K p u v σ))
          (K.mul (K.add (sg K (p * q)) (K.mul (sg K (p + q + 1)) (sg K (p * q + p + q)))) (cup K q v u σ)) := by
        rw [f1, f2]; lib_ring
    _ = _ := by lib_ring

end SimpCup1G

#print axioms SimpCup1G.exists_le
#print axioms SimpCup1G.len_front
#print axioms SimpCup1G.len_mid
#print axioms SimpCup1G.du_zero
#print axioms SimpCup1G.dv_zero
#print axioms SimpCup1G.sg_comm
#print axioms SimpCup1G.graded_comm
