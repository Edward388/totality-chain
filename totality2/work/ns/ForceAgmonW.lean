/-
  ns/ForceAgmonW.lean — T37 (goal G859c2b2, piece a): the H¹-weighted Galerkin force bound with a cubic cut,
  uniform in the truncation, over an ordered field. For integer modes (nonzero, distinct on l, |k|_∞ ≤ M + 1) and a
  cut Kc + 1 ≤ M, with μ_p = |k_p|_∞ (|k_p|_∞ ≤ Kc + 1), μ_p = |k_p|_∞³/(Kc+2)² (above), ν_p = 1/μ_p:
    force_agmonW   Σ_r w_r|N_r(u,v)|² ≤ ι²·(Z(u) + B(u)/(Kc+2)⁴)·(2·S₁·Z(v) + 2·S₀·A(v)),
      S₁ = 3·(108(Kc+1)³ + 108(Kc+2)³),  S₀ = 108(Kc+1) + 108(Kc+2),
  Z = Σ w|·|², A = Σ w²|·|², B = Σ w³|·|² (w = |k|²). With (Kc+2)⁴ ≈ B/Z the right side is
  ≲ Z^{5/4}B^{3/4} + Z^{3/4}·A·B^{1/4}, the weighted force bound for the uniform H² step on large data (G859c2c).
  ForceSobW.total_sobW with the cut; Σν² and Σν²w from LatticeBound2 (low) and LatticeTail4 (high).

  Lean 4 core plus ns/ForceAgmon.
-/
import ns.ForceAgmon

namespace ForceAgmonW
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4 ForceAgmon

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem lsum_le_on (f g : I → R) : ∀ l : List I, (∀ p, p ∈ l → Le K O.toCone (f p) (g p)) →
    Le K O.toCone (lsum K f l) (lsum K g l)
  | [], _ => le_refl' K O.toCone _
  | x :: l, h => le_add' K O.toCone _ _ _ _ (h x (List.Mem.head _)) (lsum_le_on f g l (fun p hp => h p (List.Mem.tail _ hp)))

theorem le_eq (x y : R) (h : x = y) : Le K O.toCone x y := by
  rw [h]; exact le_refl' K O.toCone y

def mu3 (kz : I → Mode) (Kc : Nat) (p : I) : R :=
  cond (low kz Kc p) (nn K kz p)
    (K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (nn K kz p)) (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))))

def nu3 (kz : I → Mode) (Kc : Nat) (p : I) : R :=
  cond (low kz Kc p) (ivn K inv kz p)
    (K.mul (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (ivn K inv kz p)) (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))

include O mul_inv h10 in
theorem munu3c (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (Kc : Nat) (p : I) :
    K.mul (mu3 K inv kz Kc p) (nu3 K inv kz Kc p) = K.one := by
  have e := nn_ivn K O inv mul_inv h10 kz h1 p
  unfold mu3 nu3
  cases low kz Kc p with
  | true => exact e
  | false =>
    have ec : K.mul (castN K (Kc + 2)) (iv K inv (Kc + 2)) = K.one := iv_mul K O inv mul_inv h10 (Kc + 1)
    show K.mul (K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (nn K kz p)) (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))))
      (K.mul (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (ivn K inv kz p)) (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))
      = K.one
    calc _ = K.mul (K.mul (K.mul (K.mul (nn K kz p) (ivn K inv kz p)) (K.mul (nn K kz p) (ivn K inv kz p)))
            (K.mul (nn K kz p) (ivn K inv kz p)))
          (K.mul (K.mul (castN K (Kc + 2)) (iv K inv (Kc + 2))) (K.mul (castN K (Kc + 2)) (iv K inv (Kc + 2)))) := by
          lib_ring
      _ = K.one := by rw [e, ec]; lib_ring

/-- the u-side weight: μ²|u|² ≤ w|u|² + iv(Kc+2)⁴·w³|u|² -/
theorem mu3_le (kz : I → Mode) (Kc : Nat) (u : I → V3 R) (p : I) :
    Le K O.toCone (K.mul (K.mul (mu3 K inv kz Kc p) (mu3 K inv kz Kc p)) (dot3 K (u p) (u p)))
      (K.add (K.mul (wt K kz p) (dot3 K (u p) (u p)))
        (K.mul (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))) (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))))
          (K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (u p) (u p))))) := by
  have hw : Le K O.toCone (K.mul (nn K kz p) (nn K kz p)) (wt K kz p) := nrm_le_dot K O.toCone (kz p)
  have hu : O.nn (dot3 K (u p) (u p)) := dot3_nn K O.toCone _
  have hwn : O.nn (wt K kz p) := dot3_nn K O.toCone _
  have hn2 : O.nn (K.mul (nn K kz p) (nn K kz p)) := O.nn_sq _
  have nnT : O.nn (K.mul (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))) (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))))
      (K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (u p) (u p)))) :=
    O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) hwn) hu)
  unfold mu3
  cases low kz Kc p with
  | true =>
    have s := le_mul_right' K O.toCone hw hu
    exact le_trans' K O.toCone _ _ _ s ⟨_, nnT, rfl⟩
  | false =>
    have s4 := WeightedCS.le_mul_both' K O.toCone _ _ _ _ hn2 hwn hw hw
    have s6 := WeightedCS.le_mul_both' K O.toCone _ _ _ _ (O.nn_mul _ _ hn2 hn2) hwn s4 hw
    have s := le_mul_right' K O.toCone s6
      (O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq (iv K inv (Kc + 2))) (O.nn_sq (iv K inv (Kc + 2)))) hu)
    have e1 : K.mul (K.mul (K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (nn K kz p))
          (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))))
        (K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (nn K kz p)) (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))))
        (dot3 K (u p) (u p))
        = K.mul (K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p))) (K.mul (nn K kz p) (nn K kz p)))
          (K.mul (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))) (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))))
            (dot3 K (u p) (u p))) := by lib_ring
    show Le K O.toCone (K.mul (K.mul (K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (nn K kz p))
          (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))))
        (K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (nn K kz p)) (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))))
        (dot3 K (u p) (u p))) _
    rw [e1]
    refine le_trans' K O.toCone _ _ _ s ⟨K.mul (wt K kz p) (dot3 K (u p) (u p)), O.nn_mul _ _ hwn hu, ?_⟩
    lib_ring

include mul_inv h10 in
/-- above the cut, 1/|k|_∞² ≤ 1/(Kc+2)² -/
theorem ivn_sq_le (kz : I → Mode) (Kc : Nat) (p : I) (h : Kc + 2 ≤ nrm (kz p)) :
    Le K O.toCone (K.mul (ivn K inv kz p) (ivn K inv kz p)) (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))) := by
  have e : ivn K inv kz p = iv K inv (nrm (kz p)) := rfl
  rw [e]
  cases hn : nrm (kz p) with
  | zero => rw [hn] at h; exact absurd h (Nat.not_succ_le_zero _)
  | succ b =>
    rw [hn] at h
    have hb : Kc + 1 ≤ b := Nat.le_of_succ_le_succ h
    have a := LatticeTail.iv_anti K O inv mul_inv h10 (Kc + 1) b hb
    exact EnstLocal.sq_mono K O _ _ (iv_nn K O inv mul_inv h10 b) (iv_nn K O inv mul_inv h10 (Kc + 1)) a

theorem low_true (kz : I → Mode) (Kc : Nat) (l : List I) (p : I) (hp : p ∈ l.filter (low kz Kc)) :
    low kz Kc p = true := (mem_filter_inv _ p l hp).1

theorem low_false (kz : I → Mode) (Kc : Nat) (l : List I) (p : I) (hp : p ∈ l.filter (fun p => !(low kz Kc p))) :
    low kz Kc p = false := by
  have hq1 := (mem_filter_inv _ p l hp).1
  cases e2 : low kz Kc p with
  | false => rfl
  | true => rw [e2] at hq1; exact nomatch hq1

theorem low_nrm (kz : I → Mode) (Kc : Nat) (p : I) (h : low kz Kc p = true) : nrm (kz p) ≤ Kc + 1 :=
  ble_le _ _ h

theorem high_nrm (kz : I → Mode) (Kc : Nat) (p : I) (h : low kz Kc p = false) : Kc + 2 ≤ nrm (kz p) :=
  gt_of_ble_false _ _ h

include mul_inv h10 in
/-- Σν² ≤ 108(Kc+1) + 108(Kc+2) for the cubic cut -/
theorem nu3_sum0 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (Kc M : Nat) (hKM : Kc + 1 ≤ M) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) :
    Le K O.toCone (lsum K (fun p => K.mul (nu3 K inv kz Kc p) (nu3 K inv kz Kc p)) l)
      (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2)))) := by
  rw [lsum_split K (low kz Kc)]
  have eL : lsum K (fun p => K.mul (nu3 K inv kz Kc p) (nu3 K inv kz Kc p)) (l.filter (low kz Kc))
      = lsum K (fun p => f2 K inv (nrm (kz p))) (l.filter (low kz Kc)) := by
    apply lsum_congr_mem
    intro p hp
    unfold nu3; rw [low_true kz Kc l p hp]; rfl
  have c4 : O.nn (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))
      (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))))) :=
    O.nn_mul _ _ (O.nn_sq _) (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _))
  have hH : Le K O.toCone
      (lsum K (fun p => K.mul (nu3 K inv kz Kc p) (nu3 K inv kz Kc p)) (l.filter (fun p => !(low kz Kc p))))
      (lsum K (fun p => K.mul (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))
          (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))))) (f4 K inv (nrm (kz p)))) (l.filter (fun p => !(low kz Kc p)))) := by
    apply lsum_le_on K O
    intro p hp
    have hl := low_false kz Kc l p hp
    have hiv := ivn_sq_le K O inv mul_inv h10 kz Kc p (high_nrm kz Kc p hl)
    have cn : O.nn (K.mul (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))
        (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (K.mul (ivn K inv kz p) (ivn K inv kz p)))) :=
      O.nn_mul _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _)) (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _))
    have m := le_mul_nn K O.toCone _ _ _ cn hiv
    unfold nu3; rw [hl]
    show Le K O.toCone (K.mul (K.mul (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (ivn K inv kz p))
        (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))
        (K.mul (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (ivn K inv kz p)) (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))))
      (K.mul (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))
          (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))))
        (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (K.mul (ivn K inv kz p) (ivn K inv kz p))))
    have e1 : K.mul (K.mul (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (ivn K inv kz p))
        (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))
        (K.mul (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (ivn K inv kz p)) (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))
        = K.mul (K.mul (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))
          (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (K.mul (ivn K inv kz p) (ivn K inv kz p))))
          (K.mul (ivn K inv kz p) (ivn K inv kz p)) := by lib_ring
    have e2 : K.mul (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))
          (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))))
        (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (K.mul (ivn K inv kz p) (ivn K inv kz p)))
        = K.mul (K.mul (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))
          (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (K.mul (ivn K inv kz p) (ivn K inv kz p))))
          (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))) := by lib_ring
    rw [e1, e2]; exact m
  rw [lsum_mul_left, lsum_norms K (f4 K inv) kz] at hH
  rw [eL, lsum_norms K (f2 K inv) kz]
  have L1 := lattice_bound2 K O inv mul_inv h10 ((l.filter (low kz Kc)).map kz)
    (pw_map kz _ (pw_filter _ _ l hd))
    (fun k hk => by have ⟨q, _, e⟩ := mem_map_inv kz k _ hk; rw [← e]; exact h1 q) Kc
    (fun k hk => by
      have ⟨q, hq, e⟩ := mem_map_inv kz k _ hk
      rw [← e]; exact low_nrm kz Kc q (low_true kz Kc l q hq))
  have L2 := lattice_tail4 K O inv mul_inv h10 ((l.filter (fun p => !(low kz Kc p))).map kz)
    (pw_map kz _ (pw_filter _ _ l hd)) (Kc + 1) M hKM
    (fun k hk => by
      have ⟨q, hq, e⟩ := mem_map_inv kz k _ hk
      rw [← e]; exact high_nrm kz Kc q (low_false kz Kc l q hq))
    (fun k hk => by have ⟨q, hq, e⟩ := mem_map_inv kz k _ hk; rw [← e]; exact hM q (mem_filter_inv _ q l hq).2)
  have L2'' := le_mul_nn K O.toCone _ _ _ c4 L2
  have L2' : Le K O.toCone (K.mul (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))
        (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))))) (AbelCount.lsumN K (f4 K inv) (norms ((l.filter (fun p => !(low kz Kc p))).map kz))))
      (K.mul (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))
        (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))))) (K.mul (castN K 108) (iv K inv (Kc + 2)))) := L2''
  have ec : K.mul (castN K (Kc + 2)) (iv K inv (Kc + 2)) = K.one := iv_mul K O inv mul_inv h10 (Kc + 1)
  have e3 : K.mul (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))
        (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))))) (K.mul (castN K 108) (iv K inv (Kc + 2)))
      = K.mul (castN K 108) (castN K (Kc + 2)) := by
    calc _ = K.mul (K.mul (castN K 108) (castN K (Kc + 2)))
          (K.mul (K.mul (castN K (Kc + 2)) (iv K inv (Kc + 2))) (K.mul (K.mul (castN K (Kc + 2)) (iv K inv (Kc + 2)))
            (K.mul (castN K (Kc + 2)) (iv K inv (Kc + 2))))) := by lib_ring
      _ = _ := by rw [ec]; lib_ring
  rw [e3] at L2'
  exact le_add' K O.toCone _ _ _ _ L1 (le_trans' K O.toCone _ _ _ hH L2')

include mul_inv h10 in
/-- Σν²w ≤ 3·(108(Kc+1)³ + 108(Kc+2)³) for the cubic cut -/
theorem nu3_sum1 (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (Kc M : Nat) (hKM : Kc + 1 ≤ M) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) :
    Le K O.toCone (lsum K (fun p => K.mul (K.mul (nu3 K inv kz Kc p) (nu3 K inv kz Kc p)) (wt K kz p)) l)
      (K.mul (castN K 3) (K.add (K.mul (K.mul (castN K (Kc + 1)) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 1))))
        (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (castN K 108) (castN K (Kc + 2)))))) := by
  have e3c : castN K 3 = K.add K.one (K.add K.one (K.add K.one K.zero)) := rfl
  rw [lsum_split K (low kz Kc)]
  -- low part: ν²w ≤ 3(Kc+1)²·|k|_∞^{-2}
  have hL : Le K O.toCone
      (lsum K (fun p => K.mul (K.mul (nu3 K inv kz Kc p) (nu3 K inv kz Kc p)) (wt K kz p)) (l.filter (low kz Kc)))
      (lsum K (fun p => K.mul (K.mul (castN K 3) (K.mul (castN K (Kc + 1)) (castN K (Kc + 1)))) (f2 K inv (nrm (kz p))))
        (l.filter (low kz Kc))) := by
    apply lsum_le_on K O
    intro p hp
    have hl := low_true kz Kc l p hp
    have c1 := RatModel.cast_mono K O.toCone _ _ (low_nrm kz Kc p hl)
    have s2 := EnstLocal.sq_mono K O _ _ (RatModel.nn_cast K O.toCone _) (RatModel.nn_cast K O.toCone _) c1
    have w3 := dot_le_3nrm K O (kz p)
    have s3 := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ s2 s2) s2
    have w3' := le_trans' K O.toCone _ _ _ w3 s3
    have m := le_mul_nn K O.toCone (K.mul (ivn K inv kz p) (ivn K inv kz p)) _ _ (O.nn_sq _) w3'
    unfold nu3; rw [hl]
    show Le K O.toCone (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (dot3 K (kvec K (kz p)) (kvec K (kz p))))
      (K.mul (K.mul (castN K 3) (K.mul (castN K (Kc + 1)) (castN K (Kc + 1)))) (K.mul (ivn K inv kz p) (ivn K inv kz p)))
    have e : K.mul (K.mul (castN K 3) (K.mul (castN K (Kc + 1)) (castN K (Kc + 1)))) (K.mul (ivn K inv kz p) (ivn K inv kz p))
        = K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p))
          (K.add (K.add (K.mul (castN K (Kc + 1)) (castN K (Kc + 1))) (K.mul (castN K (Kc + 1)) (castN K (Kc + 1))))
            (K.mul (castN K (Kc + 1)) (castN K (Kc + 1)))) := by rw [e3c]; lib_ring
    rw [e]; exact m
  -- high part: ν²w ≤ 3(Kc+2)⁴·|k|_∞^{-4}
  have hH : Le K O.toCone
      (lsum K (fun p => K.mul (K.mul (nu3 K inv kz Kc p) (nu3 K inv kz Kc p)) (wt K kz p)) (l.filter (fun p => !(low kz Kc p))))
      (lsum K (fun p => K.mul (K.mul (castN K 3) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))
          (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))) (f4 K inv (nrm (kz p)))) (l.filter (fun p => !(low kz Kc p)))) := by
    apply lsum_le_on K O
    intro p hp
    have hl := low_false kz Kc l p hp
    have e := nn_ivn K O inv mul_inv h10 kz h1 p
    have w3 := dot_le_3nrm K O (kz p)
    have cn : O.nn (K.mul (K.mul (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (ivn K inv kz p))
        (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))
        (K.mul (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (ivn K inv kz p)) (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))) :=
      O.nn_sq _
    have m := le_mul_nn K O.toCone _ _ _ cn w3
    unfold nu3; rw [hl]
    show Le K O.toCone (K.mul (K.mul (K.mul (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (ivn K inv kz p))
        (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))
        (K.mul (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (ivn K inv kz p)) (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))))
        (dot3 K (kvec K (kz p)) (kvec K (kz p))))
      (K.mul (K.mul (castN K 3) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))))
        (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (K.mul (ivn K inv kz p) (ivn K inv kz p))))
    refine le_trans' K O.toCone _ _ _ m ?_
    apply le_eq K O
    calc _ = K.mul (K.mul (K.mul (castN K 3) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))))
            (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (K.mul (ivn K inv kz p) (ivn K inv kz p))))
          (K.mul (K.mul (nn K kz p) (ivn K inv kz p)) (K.mul (nn K kz p) (ivn K inv kz p))) := by
          show K.mul _ (K.add (K.add (K.mul (castN K (nrm (kz p))) (castN K (nrm (kz p))))
              (K.mul (castN K (nrm (kz p))) (castN K (nrm (kz p))))) (K.mul (castN K (nrm (kz p))) (castN K (nrm (kz p))))) = _
          rw [e3c]; unfold nn; lib_ring
      _ = _ := by rw [e]; lib_ring
  rw [lsum_mul_left, lsum_norms K (f2 K inv) kz] at hL
  rw [lsum_mul_left, lsum_norms K (f4 K inv) kz] at hH
  have L1 := lattice_bound2 K O inv mul_inv h10 ((l.filter (low kz Kc)).map kz)
    (pw_map kz _ (pw_filter _ _ l hd))
    (fun k hk => by have ⟨q, _, e⟩ := mem_map_inv kz k _ hk; rw [← e]; exact h1 q) Kc
    (fun k hk => by
      have ⟨q, hq, e⟩ := mem_map_inv kz k _ hk
      rw [← e]; exact low_nrm kz Kc q (low_true kz Kc l q hq))
  have L2 := lattice_tail4 K O inv mul_inv h10 ((l.filter (fun p => !(low kz Kc p))).map kz)
    (pw_map kz _ (pw_filter _ _ l hd)) (Kc + 1) M hKM
    (fun k hk => by
      have ⟨q, hq, e⟩ := mem_map_inv kz k _ hk
      rw [← e]; exact high_nrm kz Kc q (low_false kz Kc l q hq))
    (fun k hk => by have ⟨q, hq, e⟩ := mem_map_inv kz k _ hk; rw [← e]; exact hM q (mem_filter_inv _ q l hq).2)
  have n3 : O.nn (castN K 3) := RatModel.nn_cast K O.toCone 3
  have L1' := le_mul_nn K O.toCone (K.mul (castN K 3) (K.mul (castN K (Kc + 1)) (castN K (Kc + 1)))) _ _
    (O.nn_mul _ _ n3 (O.nn_sq _)) L1
  have L2'' := le_mul_nn K O.toCone (K.mul (castN K 3) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))
      (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))) _ _
    (O.nn_mul _ _ n3 (O.nn_mul _ _ (O.nn_sq _) (O.nn_sq _))) L2
  have L2' : Le K O.toCone (K.mul (K.mul (castN K 3) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))
      (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))) (AbelCount.lsumN K (f4 K inv) (norms ((l.filter (fun p => !(low kz Kc p))).map kz))))
      (K.mul (K.mul (castN K 3) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))
      (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))))) (K.mul (castN K 108) (iv K inv (Kc + 2)))) := L2''
  have ec : K.mul (castN K (Kc + 2)) (iv K inv (Kc + 2)) = K.one := iv_mul K O inv mul_inv h10 (Kc + 1)
  have e4 : K.mul (K.mul (castN K 3) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))))
        (K.mul (castN K 108) (iv K inv (Kc + 2)))
      = K.mul (castN K 3) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (castN K 108) (castN K (Kc + 2)))) := by
    calc _ = K.mul (K.mul (castN K 3) (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (castN K 108) (castN K (Kc + 2)))))
          (K.mul (castN K (Kc + 2)) (iv K inv (Kc + 2))) := by lib_ring
      _ = _ := by rw [ec]; lib_ring
  rw [e4] at L2'
  have T := le_add' K O.toCone _ _ _ _ (le_trans' K O.toCone _ _ _ hL L1') (le_trans' K O.toCone _ _ _ hH L2')
  refine le_trans' K O.toCone _ _ _ T ?_
  apply le_eq K O
  lib_ring

include mul_inv h10 in
/-- **The H¹-weighted force bound with the cubic cut.** -/
theorem force_agmonW (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u v : I → V3 R) (Kc M : Nat) (hKM : Kc + 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) :
    Le K O.toCone (lsum K (fun r => K.mul (wt K kz r) (dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u v r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u v r))) l)
      (K.mul (K.mul ι ι)
        (K.mul (K.add (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l)
            (K.mul (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))) (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))))
              (lsum K (fun p => K.mul (K.mul (K.mul (wt K kz p) (wt K kz p)) (wt K kz p)) (dot3 K (u p) (u p))) l)))
          (K.add
            (K.mul (K.add K.one K.one) (K.mul
              (K.mul (castN K 3) (K.add (K.mul (K.mul (castN K (Kc + 1)) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 1))))
                (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (castN K 108) (castN K (Kc + 2))))))
              (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l)))
            (K.mul (K.add K.one K.one) (K.mul
              (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))
              (lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (v q) (v q))) l)))))) := by
  have T := total_sobW K O.toCone l (TriadSparse.delta K kz) ι (kv K kz) u v
    (mu3 K inv kz Kc) (nu3 K inv kz Kc) (wt K kz) (fun r => dot3_nn K O.toCone _)
    (fun p q r => delta_tri K O.toCone kz p q r) (delta01 K kz) (munu3c K O inv mul_inv h10 kz h1 Kc)
    (fun p r => TriadSparse.spA K O.toCone kz l hd p r) (fun p q => TriadSparse.spB K O.toCone kz l hd p q)
  refine le_trans' K O.toCone _ _ _ T ?_
  have hH := lsum_le K O.toCone _ _ (fun p => mu3_le K O inv kz Kc u p) l
  rw [lsum_add, lsum_mul_left] at hH
  have e : lsum K (fun p => lsum K (fun q => K.mul (K.mul (K.mul (nu3 K inv kz Kc p) (nu3 K inv kz Kc p))
        (K.add (K.add (wt K kz p) (wt K kz p)) (K.add (wt K kz q) (wt K kz q))))
        (K.mul (dot3 K (kv K kz q) (kv K kz q)) (dot3 K (v q) (v q)))) l) l
      = K.add (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (K.mul (nu3 K inv kz Kc p) (nu3 K inv kz Kc p)) (wt K kz p)) l)
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l)))
          (K.mul (K.add K.one K.one) (K.mul (lsum K (fun p => K.mul (nu3 K inv kz Kc p) (nu3 K inv kz Kc p)) l)
            (lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (v q) (v q))) l))) := by
    rw [← double_factor, ← double_factor, ← lsum_add]
    apply lsum_ext; intro p
    rw [← lsum_add]
    apply lsum_ext; intro q
    show K.mul (K.mul (K.mul (nu3 K inv kz Kc p) (nu3 K inv kz Kc p))
        (K.add (K.add (wt K kz p) (wt K kz p)) (K.add (wt K kz q) (wt K kz q))))
        (K.mul (wt K kz q) (dot3 K (v q) (v q)))
      = K.add (K.mul (K.add K.one K.one) (K.mul (K.mul (K.mul (nu3 K inv kz Kc p) (nu3 K inv kz Kc p)) (wt K kz p))
          (K.mul (wt K kz q) (dot3 K (v q) (v q)))))
        (K.mul (K.add K.one K.one) (K.mul (K.mul (nu3 K inv kz Kc p) (nu3 K inv kz Kc p))
          (K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (v q) (v q)))))
    lib_ring
  rw [e]
  have two : O.nn (K.add K.one K.one) := O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)
  have hZv : O.nn (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l) :=
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
  have hAv : O.nn (lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (v q) (v q))) l) :=
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have S1 := nu3_sum1 K O inv mul_inv h10 l kz hd h1 Kc M hKM hM
  have S0 := nu3_sum0 K O inv mul_inv h10 l kz hd h1 Kc M hKM hM
  have hD := le_add' K O.toCone _ _ _ _ (le_mul_nn K O.toCone _ _ _ two (le_mul_right' K O.toCone S1 hZv))
    (le_mul_nn K O.toCone _ _ _ two (le_mul_right' K O.toCone S0 hAv))
  have hHn : O.nn (lsum K (fun p => K.mul (K.mul (mu3 K inv kz Kc p) (mu3 K inv kz Kc p)) (dot3 K (u p) (u p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have n108 := RatModel.nn_cast K O.toCone 108
  have nC := fun n => RatModel.nn_cast K O.toCone n
  have hDn : O.nn (K.add
      (K.mul (K.add K.one K.one) (K.mul
        (K.mul (castN K 3) (K.add (K.mul (K.mul (castN K (Kc + 1)) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 1))))
          (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (castN K 108) (castN K (Kc + 2))))))
        (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l)))
      (K.mul (K.add K.one K.one) (K.mul
        (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))
        (lsum K (fun q => K.mul (K.mul (wt K kz q) (wt K kz q)) (dot3 K (v q) (v q))) l)))) :=
    O.nn_add _ _
      (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_mul _ _ (nC 3) (O.nn_add _ _ (O.nn_mul _ _ (O.nn_sq _) (O.nn_mul _ _ n108 (nC _)))
        (O.nn_mul _ _ (O.nn_sq _) (O.nn_mul _ _ n108 (nC _))))) hZv))
      (O.nn_mul _ _ two (O.nn_mul _ _ (O.nn_add _ _ (O.nn_mul _ _ n108 (nC _)) (O.nn_mul _ _ n108 (nC _))) hAv))
  have hB := WeightedCS.le_mul_both' K O.toCone _ _ _ _ hHn hDn hH hD
  exact le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) hB

end Gen

end ForceAgmonW

#print axioms ForceAgmonW.lsum_le_on
#print axioms ForceAgmonW.le_eq
#print axioms ForceAgmonW.munu3c
#print axioms ForceAgmonW.mu3_le
#print axioms ForceAgmonW.ivn_sq_le
#print axioms ForceAgmonW.low_true
#print axioms ForceAgmonW.low_false
#print axioms ForceAgmonW.low_nrm
#print axioms ForceAgmonW.high_nrm
#print axioms ForceAgmonW.nu3_sum0
#print axioms ForceAgmonW.nu3_sum1
#print axioms ForceAgmonW.force_agmonW
