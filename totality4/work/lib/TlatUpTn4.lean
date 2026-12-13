/-
  lib/TlatUpTn4.lean — T46 shared library, fourth part of U_p T_n = T_n U_p ((n + 1, p) coprime): the relation
  matching a pair t = ((A, B, D), b) of the U_p T_n sum (corner A b + p B) with a pair s = ((A', B', D'), b') of the
  T_n U_p sum (corner B' + b' D'): both triples valid, A = A', D = D' and p D | (A b + p B) − (B' + b' D').
  Each valid t has exactly one partner s with b' < p (division of the corner by D, via HeckeMulAr.crt with A_y = 1),
  and each valid s has exactly one partner t with b < p (Chinese remainder theorem with A_y = A, coprime to p).
    relU                 the relation
    partner_R, partner_L the unique partners, as "relU = one-hot" on b < p
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatUpTn3
import lib.HeckeMulAr
import lib.IntDvdB

namespace LibTlatUpTn4
open DetChain LibRing LibHamSplit LibSL2Z LibGamma0 LibHeckeSum LibTlatUpTn2 LibTlatUpTn3 LibCRTList

/-- The matching relation. -/
def relU (q n : Nat) (t s : (Nat × Nat × Nat) × Nat) : Bool :=
  validB n t.1 && (validB n s.1 && (Nat.beq t.1.1 s.1.1 && (Nat.beq t.1.2.2 s.1.2.2 &&
    LibIntDvdB.idvB ((q + 2) * t.1.2.2) (Z.add (betaL (q + 2) t) (Z.neg (betaR s))))))

theorem beq_self : ∀ x : Nat, Nat.beq x x = true
  | 0 => rfl
  | x + 1 => beq_self x

theorem dv_comb (m e1 e2 e a b : Int) (h1 : dv Z m e1) (h2 : dv Z m e2)
    (he : e = Z.add (Z.mul a e1) (Z.mul b e2)) : dv Z m e := by
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  refine ⟨Z.add (Z.mul a k1) (Z.mul b k2), ?_⟩
  rw [he, hk1, hk2]; lib_ring

theorem pos_of_valid {n A B D : Nat} (h : validB n (A, B, D) = true) : 0 < D :=
  Nat.lt_of_le_of_lt (Nat.zero_le B) (valid_spec h).2

theorem cop_of_valid {n A B D P : Nat} (h : validB n (A, B, D) = true) (hc : cop (n + 1) P) : cop A P :=
  fun d hdA hdP => hc d (by
    obtain ⟨c, hcA⟩ := hdA
    exact ⟨c * D, (valid_spec h).1.symm.trans ((congrArg (fun a => a * D) hcA).trans (by lib_nat : d * c * D = d * (c * D)))⟩) hdP

/-- **Partner on the T_n U_p side** (division of the corner by D). -/
theorem partner_R (q n A B D b : Nat) (hv : validB n (A, B, D) = true) :
    ∃ B0 b0 : Nat, B0 < D ∧ b0 < q + 2 ∧ ∀ y b', b' < q + 2 →
      relU q n ((A, B, D), b) (y, b') = (decide (y = (A, B0, D)) && decide (b' = b0)) := by
  have hD := pos_of_valid hv
  obtain ⟨B0, b0, hB0, hb0, h0⟩ := LibHeckeMulAr.crt_exists 1 D (q + 2) hD (Nat.zero_lt_succ _)
    (fun d h _ => LibGcd.dvd_one' h) (A * b + (q + 2) * B)
  refine ⟨B0, b0, hB0, hb0, fun y b' hb' => bool_eq _ _ (fun hr => ?_) (fun hd => ?_)⟩
  · obtain ⟨A2, B2, D2⟩ := y
    have hy := and_l (and_r hr)
    have hA : A = A2 := Nat.eq_of_beq_eq_true (and_l (and_r (and_r hr)))
    have hDD : D = D2 := Nat.eq_of_beq_eq_true (and_l (and_r (and_r (and_r hr))))
    have hdv := LibIntDvdB.idvB_sound _ _ (and_r (and_r (and_r (and_r hr))))
    subst hA; subst hDD
    have hB2 := (valid_spec hy).2
    obtain ⟨e1, e2⟩ := LibHeckeMulAr.crt_unique 1 D (q + 2) B2 b' B0 b0 (fun d h _ => LibGcd.dvd_one' h) hD hB2 hB0 hb' hb0
      (dv_comb _ _ _ _ (Z.neg Z.one) (Z.neg Z.one) hdv h0 (by
        show _ = Z.add (Z.mul (Z.neg Z.one) (Z.add (Z.add (Z.mul (A : Int) (b : Int)) (Z.mul ((q + 2 : Nat) : Int) (B : Int)))
          (Z.neg (Z.add (B2 : Int) (Z.mul (b' : Int) (D : Int))))))
          (Z.mul (Z.neg Z.one) (Z.add (Z.add (Z.mul ((1 : Nat) : Int) (B0 : Int)) (Z.mul (b0 : Int) (D : Int)))
            (Z.neg (Z.add (Z.mul (A : Int) (b : Int)) (Z.mul ((q + 2 : Nat) : Int) (B : Int))))))
        show Z.add (Z.add (Z.mul ((1 : Nat) : Int) (B2 : Int)) (Z.mul (b' : Int) (D : Int)))
          (Z.neg (Z.add (Z.mul ((1 : Nat) : Int) (B0 : Int)) (Z.mul (b0 : Int) (D : Int)))) = _
        rw [show ((1 : Nat) : Int) = Z.one from rfl]; lib_ring))
    subst e1; subst e2
    show (decide ((A, B2, D) = (A, B2, D)) && decide (b' = b')) = true
    rw [decide_eq_true rfl, decide_eq_true rfl]; rfl
  · have hy : y = (A, B0, D) := of_decide_eq_true (and_l hd)
    have hb : b' = b0 := of_decide_eq_true (and_r hd)
    subst hy; subst hb
    show (validB n (A, B, D) && (validB n (A, B0, D) && (Nat.beq A A && (Nat.beq D D &&
      LibIntDvdB.idvB ((q + 2) * D) _)))) = true
    rw [hv, valid_mk (x := (A, B0, D)) (valid_spec hv).1 hB0, beq_self A, beq_self D,
      LibIntDvdB.idvB_complete _ (Nat.mul_pos (Nat.zero_lt_succ _) hD) _
        (dv_comb _ _ _ _ (Z.neg Z.one) Z.zero h0 h0 (by
          show Z.add (Z.add (Z.mul (A : Int) (b : Int)) (Z.mul ((q + 2 : Nat) : Int) (B : Int)))
            (Z.neg (Z.add (B0 : Int) (Z.mul (b' : Int) (D : Int)))) = _
          show _ = Z.add (Z.mul (Z.neg Z.one) (Z.add (Z.add (Z.mul ((1 : Nat) : Int) (B0 : Int)) (Z.mul (b' : Int) (D : Int)))
            (Z.neg ((A * b + (q + 2) * B : Nat) : Int)))) (Z.mul Z.zero _)
          rw [show ((A * b + (q + 2) * B : Nat) : Int)
            = Z.add (Z.mul (A : Int) (b : Int)) (Z.mul ((q + 2 : Nat) : Int) (B : Int)) from rfl,
            show ((1 : Nat) : Int) = Z.one from rfl]
          lib_ring))]
    rfl

/-- **Partner on the U_p T_n side** (Chinese remainder theorem, A coprime to p). -/
theorem partner_L (q n A B' D b' : Nat) (hc : cop (n + 1) (q + 2)) (hv : validB n (A, B', D) = true) :
    ∃ B1 b1 : Nat, B1 < D ∧ b1 < q + 2 ∧ ∀ x b, b < q + 2 →
      relU q n (x, b) ((A, B', D), b') = (decide (x = (A, B1, D)) && decide (b = b1)) := by
  have hD := pos_of_valid hv
  obtain ⟨b1, B1, hb1, hB1, h0⟩ := LibHeckeMulAr.crt_exists A (q + 2) D (Nat.zero_lt_succ _) hD
    (cop_of_valid hv hc) (B' + b' * D)
  have h0' : dv Z ((D * (q + 2) : Nat) : Int) (Z.add (Z.add (Z.mul (A : Int) (b1 : Int)) (Z.mul (B1 : Int) ((q + 2 : Nat) : Int)))
      (Z.neg (Z.add (B' : Int) (Z.mul (b' : Int) (D : Int))))) := h0
  have sw : ∀ e : Int, dv Z ((D * (q + 2) : Nat) : Int) e → dv Z (((q + 2) * D : Nat) : Int) e := fun e ⟨k, hk⟩ =>
    ⟨k, by
      show e = Z.mul (Z.mul ((q + 2 : Nat) : Int) (D : Int)) k
      rw [show e = Z.mul (Z.mul (D : Int) ((q + 2 : Nat) : Int)) k from hk]; lib_ring⟩
  refine ⟨B1, b1, hB1, hb1, fun x b hb => bool_eq _ _ (fun hr => ?_) (fun hd => ?_)⟩
  · obtain ⟨A2, B2, D2⟩ := x
    have hx := and_l hr
    have hA : A2 = A := Nat.eq_of_beq_eq_true (and_l (and_r (and_r hr)))
    have hDD : D2 = D := Nat.eq_of_beq_eq_true (and_l (and_r (and_r (and_r hr))))
    have hdv := LibIntDvdB.idvB_sound _ _ (and_r (and_r (and_r (and_r hr))))
    subst hA; subst hDD
    have hB2 := (valid_spec hx).2
    obtain ⟨e1, e2⟩ := LibHeckeMulAr.crt_unique A2 (q + 2) D2 b B2 b1 B1 (cop_of_valid hv hc) (Nat.zero_lt_succ _)
      hb hb1 hB2 hB1
      (by
        obtain ⟨k1, hk1⟩ := hdv
        obtain ⟨k0, hk0⟩ := h0'
        refine ⟨Z.add k1 (Z.neg k0), ?_⟩
        have hk1' : Z.add (Z.add (Z.mul (A2 : Int) (b : Int)) (Z.mul ((q + 2 : Nat) : Int) (B2 : Int)))
            (Z.neg (Z.add (B' : Int) (Z.mul (b' : Int) (D2 : Int)))) = Z.mul (Z.mul ((q + 2 : Nat) : Int) (D2 : Int)) k1 := hk1
        have hk0' : Z.add (Z.add (Z.mul (A2 : Int) (b1 : Int)) (Z.mul (B1 : Int) ((q + 2 : Nat) : Int)))
            (Z.neg (Z.add (B' : Int) (Z.mul (b' : Int) (D2 : Int)))) = Z.mul (Z.mul (D2 : Int) ((q + 2 : Nat) : Int)) k0 := hk0
        show Z.add (Z.add (Z.mul (A2 : Int) (b : Int)) (Z.mul (B2 : Int) ((q + 2 : Nat) : Int)))
            (Z.neg (Z.add (Z.mul (A2 : Int) (b1 : Int)) (Z.mul (B1 : Int) ((q + 2 : Nat) : Int))))
          = Z.mul (Z.mul (D2 : Int) ((q + 2 : Nat) : Int)) (Z.add k1 (Z.neg k0))
        calc _ = Z.add (Z.add (Z.add (Z.mul (A2 : Int) (b : Int)) (Z.mul ((q + 2 : Nat) : Int) (B2 : Int)))
                  (Z.neg (Z.add (B' : Int) (Z.mul (b' : Int) (D2 : Int)))))
                (Z.neg (Z.add (Z.add (Z.mul (A2 : Int) (b1 : Int)) (Z.mul (B1 : Int) ((q + 2 : Nat) : Int)))
                  (Z.neg (Z.add (B' : Int) (Z.mul (b' : Int) (D2 : Int)))))) := by lib_ring
          _ = _ := by rw [hk1', hk0']; lib_ring)
    subst e1; subst e2
    show (decide ((A2, B2, D2) = (A2, B2, D2)) && decide (b = b)) = true
    rw [decide_eq_true rfl, decide_eq_true rfl]; rfl
  · have hx : x = (A, B1, D) := of_decide_eq_true (and_l hd)
    have hb' : b = b1 := of_decide_eq_true (and_r hd)
    subst hx; subst hb'
    show (validB n (A, B1, D) && (validB n (A, B', D) && (Nat.beq A A && (Nat.beq D D &&
      LibIntDvdB.idvB ((q + 2) * D) _)))) = true
    rw [valid_mk (x := (A, B1, D)) (valid_spec hv).1 hB1, hv, beq_self A, beq_self D,
      LibIntDvdB.idvB_complete _ (Nat.mul_pos (Nat.zero_lt_succ _) hD) _ (sw _ (dv_comb _ _ _ _ Z.one Z.zero h0' h0' (by
        show Z.add (Z.add (Z.mul (A : Int) (b : Int)) (Z.mul ((q + 2 : Nat) : Int) (B1 : Int)))
          (Z.neg (Z.add (B' : Int) (Z.mul (b' : Int) (D : Int)))) = _
        lib_ring)))]
    rfl

end LibTlatUpTn4

#print axioms LibTlatUpTn4.beq_self
#print axioms LibTlatUpTn4.dv_comb
#print axioms LibTlatUpTn4.pos_of_valid
#print axioms LibTlatUpTn4.cop_of_valid
#print axioms LibTlatUpTn4.partner_R
#print axioms LibTlatUpTn4.partner_L
