/-
  ns/ForceAgmon.lean — T37 cycle 1958 (goal G859c2b1, piece e): the Galerkin force bound with the Agmon cut, uniform
  in the truncation, over an ordered field. For integer modes (nonzero, distinct on l, |k|_∞ ≤ M + 1) and a cut
  Kc + 1 ≤ M, with the weights μ_p = |k_p|_∞ (|k_p|_∞ ≤ Kc + 1) and μ_p = |k_p|_∞²/(Kc + 2) (above), ν_p = 1/μ_p:
    force_agmon   Σ_r |N_r(u,v)|² ≤ ι²·(Z(u) + A(u)/(Kc+2)²)·((108(Kc+1) + 108(Kc+2))·Z(v)),
  Z = Σ w|·|², A = Σ w²|·|² (w = |k|²). With (Kc + 2)² ≈ A/Z this is the discrete ‖(u·∇)v‖² ≲ ‖∇u‖‖Δu‖‖∇v‖²
  (Agmon), the force bound that lets the H² step close on large data (G859c2).
  ForceSob.total_sob with the cut μ; Σν² from LatticeBound2 (low) and LatticeTail4 (high).

  Lean 4 core plus ns/ForceH2, ns/LatticeBound2, ns/LatticeTail4, ns/WeightedCS.
-/
import ns.ForceH2
import ns.LatticeBound2
import ns.LatticeTail4
import ns.WeightedCS

namespace ForceAgmon
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  ModeCount CubeCount ForceUniform NormCompare EnstGalerkin ForceTwoScale ForceSobW CastZAdd WeightH2 LatticeSum
  LatticeBound LatticeStep LatticeStep2 LatticeSum2 LatticeBound2 LatticeTail4

theorem ble_le : ∀ a b : Nat, Nat.ble a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (ble_le a b h)

theorem gt_of_ble_false : ∀ a b : Nat, Nat.ble a b = false → b < a
  | 0, _, h => nomatch h
  | a + 1, 0, _ => Nat.succ_pos a
  | a + 1, b + 1, h => Nat.succ_lt_succ (gt_of_ble_false a b h)

section Lists
variable {I : Type}

theorem mem_filter_inv (q : I → Bool) (x : I) : ∀ l : List I, x ∈ l.filter q → q x = true ∧ x ∈ l
  | [], h => nomatch h
  | y :: l, h => by
    cases hy : q y with
    | true =>
      have h' : x ∈ y :: l.filter q := by
        have e : (y :: l).filter q = y :: l.filter q := by
          show (match q y with | true => y :: l.filter q | false => l.filter q) = _
          rw [hy]
        rw [e] at h; exact h
      cases h' with
      | head => exact ⟨hy, List.Mem.head _⟩
      | tail _ h2 => have ⟨a, b⟩ := mem_filter_inv q x l h2; exact ⟨a, List.Mem.tail _ b⟩
    | false =>
      have h' : x ∈ l.filter q := by
        have e : (y :: l).filter q = l.filter q := by
          show (match q y with | true => y :: l.filter q | false => l.filter q) = _
          rw [hy]
        rw [e] at h; exact h
      have ⟨a, b⟩ := mem_filter_inv q x l h'
      exact ⟨a, List.Mem.tail _ b⟩

theorem pw_filter (Rl : I → I → Prop) (q : I → Bool) : ∀ l : List I, List.Pairwise Rl l → List.Pairwise Rl (l.filter q)
  | [], _ => List.Pairwise.nil
  | x :: l, h => by
    cases h with
    | cons hx hl =>
      cases hq : q x with
      | true =>
        have e : (x :: l).filter q = x :: l.filter q := by
          show (match q x with | true => x :: l.filter q | false => l.filter q) = _
          rw [hq]
        rw [e]
        exact List.Pairwise.cons (fun y hy => hx y (mem_filter_inv q y l hy).2) (pw_filter Rl q l hl)
      | false =>
        have e : (x :: l).filter q = l.filter q := by
          show (match q x with | true => x :: l.filter q | false => l.filter q) = _
          rw [hq]
        rw [e]
        exact pw_filter Rl q l hl

end Lists

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem lsum_split (q : I → Bool) (f : I → R) : ∀ l : List I,
    lsum K f l = K.add (lsum K f (l.filter q)) (lsum K f (l.filter (fun p => !(q p))))
  | [] => by show K.zero = K.add K.zero K.zero; lib_ring
  | x :: l => by
    have ih := lsum_split q f l
    cases hq : q x with
    | true =>
      have e1 : (x :: l).filter q = x :: l.filter q := by
        show (match q x with | true => x :: l.filter q | false => l.filter q) = _
        rw [hq]
      have e2 : (x :: l).filter (fun p => !(q p)) = l.filter (fun p => !(q p)) := by
        show (match !(q x) with | true => x :: l.filter (fun p => !(q p)) | false => l.filter (fun p => !(q p))) = _
        rw [hq]; rfl
      rw [e1, e2]
      show K.add (f x) (lsum K f l) = K.add (K.add (f x) (lsum K f (l.filter q))) (lsum K f (l.filter (fun p => !(q p))))
      rw [ih]; lib_ring
    | false =>
      have e1 : (x :: l).filter q = l.filter q := by
        show (match q x with | true => x :: l.filter q | false => l.filter q) = _
        rw [hq]
      have e2 : (x :: l).filter (fun p => !(q p)) = x :: l.filter (fun p => !(q p)) := by
        show (match !(q x) with | true => x :: l.filter (fun p => !(q p)) | false => l.filter (fun p => !(q p))) = _
        rw [hq]; rfl
      rw [e1, e2]
      show K.add (f x) (lsum K f l) = K.add (lsum K f (l.filter q)) (K.add (f x) (lsum K f (l.filter (fun p => !(q p)))))
      rw [ih]; lib_ring

theorem lsum_congr_mem (f g : I → R) : ∀ l : List I, (∀ x, x ∈ l → f x = g x) → lsum K f l = lsum K g l
  | [], _ => rfl
  | x :: l, h => by
    show K.add (f x) (lsum K f l) = K.add (g x) (lsum K g l)
    rw [h x (List.Mem.head _), lsum_congr_mem f g l (fun y hy => h y (List.Mem.tail _ hy))]

/-- the low/high predicate of the cut -/
def low (kz : I → Mode) (Kc : Nat) (p : I) : Bool := Nat.ble (nrm (kz p)) (Kc + 1)

def mu (kz : I → Mode) (Kc : Nat) (p : I) : R :=
  cond (low kz Kc p) (nn K kz p) (K.mul (K.mul (nn K kz p) (nn K kz p)) (iv K inv (Kc + 2)))

def nu (kz : I → Mode) (Kc : Nat) (p : I) : R :=
  cond (low kz Kc p) (ivn K inv kz p) (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (castN K (Kc + 2)))

include O mul_inv h10 in
theorem munu (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (Kc : Nat) (p : I) :
    K.mul (mu K inv kz Kc p) (nu K inv kz Kc p) = K.one := by
  have e := nn_ivn K O inv mul_inv h10 kz h1 p
  unfold mu nu
  cases low kz Kc p with
  | true => exact e
  | false =>
    have ec : K.mul (castN K (Kc + 2)) (iv K inv (Kc + 2)) = K.one := iv_mul K O inv mul_inv h10 (Kc + 1)
    show K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (iv K inv (Kc + 2)))
      (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (castN K (Kc + 2))) = K.one
    calc _ = K.mul (K.mul (K.mul (nn K kz p) (ivn K inv kz p)) (K.mul (nn K kz p) (ivn K inv kz p)))
          (K.mul (castN K (Kc + 2)) (iv K inv (Kc + 2))) := by lib_ring
      _ = K.one := by rw [e, ec]; lib_ring

/-- the u-side weight: μ²|u|² ≤ w|u|² + iv(Kc+2)²·w²|u|² -/
theorem mu_le (kz : I → Mode) (Kc : Nat) (u : I → V3 R) (p : I) :
    Le K O.toCone (K.mul (K.mul (mu K inv kz Kc p) (mu K inv kz Kc p)) (dot3 K (u p) (u p)))
      (K.add (K.mul (wt K kz p) (dot3 K (u p) (u p)))
        (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))) (K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))))) := by
  have hw := nrm_le_dot K O.toCone (kz p)
  have hu : O.nn (dot3 K (u p) (u p)) := dot3_nn K O.toCone _
  have hwn : O.nn (wt K kz p) := dot3_nn K O.toCone _
  have hn2 : O.nn (K.mul (nn K kz p) (nn K kz p)) := O.nn_sq _
  have nnT : O.nn (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))) (K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p)))) :=
    O.nn_mul _ _ (O.nn_sq _) (O.nn_mul _ _ (O.nn_sq _) hu)
  unfold mu
  cases low kz Kc p with
  | true =>
    have s := le_mul_right' K O.toCone hw hu
    refine le_trans' K O.toCone _ _ _ s ⟨_, nnT, rfl⟩
  | false =>
    have s4 := EnstLocal.sq_mono K O _ _ hn2 hwn hw
    have s := le_mul_right' K O.toCone s4 (O.nn_mul _ _ (O.nn_sq (iv K inv (Kc + 2))) hu)
    have e1 : K.mul (K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (iv K inv (Kc + 2)))
        (K.mul (K.mul (nn K kz p) (nn K kz p)) (iv K inv (Kc + 2)))) (dot3 K (u p) (u p))
        = K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (K.mul (nn K kz p) (nn K kz p)))
          (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2))) (dot3 K (u p) (u p))) := by lib_ring
    show Le K O.toCone (K.mul (K.mul (K.mul (K.mul (nn K kz p) (nn K kz p)) (iv K inv (Kc + 2)))
        (K.mul (K.mul (nn K kz p) (nn K kz p)) (iv K inv (Kc + 2)))) (dot3 K (u p) (u p))) _
    rw [e1]
    refine le_trans' K O.toCone _ _ _ s ⟨K.mul (wt K kz p) (dot3 K (u p) (u p)), O.nn_mul _ _ hwn hu, ?_⟩
    lib_ring

include mul_inv h10 in
/-- Σν² ≤ 108(Kc+1) + 108(Kc+2) -/
theorem nu_sum (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (Kc M : Nat) (hKM : Kc + 1 ≤ M) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) :
    Le K O.toCone (lsum K (fun p => K.mul (nu K inv kz Kc p) (nu K inv kz Kc p)) l)
      (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2)))) := by
  rw [lsum_split K (low kz Kc)]
  -- low part
  have eL : lsum K (fun p => K.mul (nu K inv kz Kc p) (nu K inv kz Kc p)) (l.filter (low kz Kc))
      = lsum K (fun p => f2 K inv (nrm (kz p))) (l.filter (low kz Kc)) := by
    apply lsum_congr_mem
    intro p hp
    have hq := (mem_filter_inv _ p l hp).1
    unfold nu; rw [hq]; rfl
  have eH : lsum K (fun p => K.mul (nu K inv kz Kc p) (nu K inv kz Kc p)) (l.filter (fun p => !(low kz Kc p)))
      = K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))
          (lsum K (fun p => f4 K inv (nrm (kz p))) (l.filter (fun p => !(low kz Kc p)))) := by
    rw [← lsum_mul_left]
    apply lsum_congr_mem
    intro p hp
    have hq := (mem_filter_inv _ p l hp).1
    have hq' : low kz Kc p = false := by
      cases e : low kz Kc p with
      | false => rfl
      | true => rw [e] at hq; exact nomatch hq
    unfold nu; rw [hq']
    show K.mul (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (castN K (Kc + 2)))
        (K.mul (K.mul (ivn K inv kz p) (ivn K inv kz p)) (castN K (Kc + 2)))
      = K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (p4 K (iv K inv (nrm (kz p))))
    unfold p4 ivn iv; lib_ring
  rw [eL, eH, lsum_norms K (f2 K inv) kz, lsum_norms K (f4 K inv) kz]
  have L1 := lattice_bound2 K O inv mul_inv h10 ((l.filter (low kz Kc)).map kz)
    (pw_map kz _ (pw_filter _ _ l hd))
    (fun k hk => by have ⟨q, _, e⟩ := mem_map_inv kz k _ hk; rw [← e]; exact h1 q) Kc
    (fun k hk => by
      have ⟨q, hq, e⟩ := mem_map_inv kz k _ hk
      rw [← e]; exact ble_le _ _ (mem_filter_inv _ q l hq).1)
  have L2 := lattice_tail4 K O inv mul_inv h10 ((l.filter (fun p => !(low kz Kc p))).map kz)
    (pw_map kz _ (pw_filter _ _ l hd)) (Kc + 1) M hKM
    (fun k hk => by
      have ⟨q, hq, e⟩ := mem_map_inv kz k _ hk
      rw [← e]
      have hq1 := (mem_filter_inv _ q l hq).1
      have hq' : low kz Kc q = false := by
        cases e2 : low kz Kc q with
        | false => rfl
        | true => rw [e2] at hq1; exact nomatch hq1
      exact gt_of_ble_false _ _ hq')
    (fun k hk => by have ⟨q, hq, e⟩ := mem_map_inv kz k _ hk; rw [← e]; exact hM q (mem_filter_inv _ q l hq).2)
  have c2 : O.nn (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) := O.nn_sq _
  have L2' := le_mul_nn K O.toCone _ _ _ c2 L2
  have ec : K.mul (castN K (Kc + 2)) (iv K inv (Kc + 2)) = K.one := iv_mul K O inv mul_inv h10 (Kc + 1)
  have e3 : K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (castN K 108) (iv K inv (Kc + 2)))
      = K.mul (castN K 108) (castN K (Kc + 2)) := by
    calc _ = K.mul (K.mul (castN K 108) (castN K (Kc + 2))) (K.mul (castN K (Kc + 2)) (iv K inv (Kc + 2))) := by
          lib_ring
      _ = _ := by rw [ec]; lib_ring
  have L2e : Le K O.toCone (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2)))
      (AbelCount.lsumN K (f4 K inv) (norms ((l.filter (fun p => !(low kz Kc p))).map kz))))
      (K.mul (K.mul (castN K (Kc + 2)) (castN K (Kc + 2))) (K.mul (castN K 108) (iv K inv (Kc + 2)))) := L2'
  rw [e3] at L2e
  exact le_add' K O.toCone _ _ _ _ L1 L2e

include mul_inv h10 in
/-- **The force bound with the Agmon cut.** -/
theorem force_agmon (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (ι : R) (u v : I → V3 R) (Kc M : Nat) (hKM : Kc + 1 ≤ M)
    (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) :
    Le K O.toCone (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u v r)
        (Nl K l (TriadSparse.delta K kz) ι (kv K kz) u v r)) l)
      (K.mul (K.mul ι ι)
        (K.mul (K.add (lsum K (fun p => K.mul (wt K kz p) (dot3 K (u p) (u p))) l)
            (K.mul (K.mul (iv K inv (Kc + 2)) (iv K inv (Kc + 2)))
              (lsum K (fun p => K.mul (K.mul (wt K kz p) (wt K kz p)) (dot3 K (u p) (u p))) l)))
          (K.mul (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))
            (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l)))) := by
  have T := total_sob K O.toCone l (TriadSparse.delta K kz) ι (kv K kz) u v (mu K inv kz Kc) (nu K inv kz Kc)
    (delta01 K kz) (munu K O inv mul_inv h10 kz h1 Kc)
    (fun p r => TriadSparse.spA K O.toCone kz l hd p r) (fun p q => TriadSparse.spB K O.toCone kz l hd p q)
  refine le_trans' K O.toCone _ _ _ T ?_
  have hH := lsum_le K O.toCone _ _ (fun p => mu_le K O inv kz Kc u p) l
  rw [lsum_add, lsum_mul_left] at hH
  have hN := nu_sum K O inv mul_inv h10 l kz hd h1 Kc M hKM hM
  have hZv : O.nn (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l) :=
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
  have hSZ := le_mul_right' K O.toCone hN hZv
  have hHn : O.nn (lsum K (fun p => K.mul (K.mul (mu K inv kz Kc p) (mu K inv kz Kc p)) (dot3 K (u p) (u p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have hS'n : O.nn (K.mul (K.add (K.mul (castN K 108) (castN K (Kc + 1))) (K.mul (castN K 108) (castN K (Kc + 2))))
      (lsum K (fun q => K.mul (wt K kz q) (dot3 K (v q) (v q))) l)) :=
    O.nn_mul _ _ (O.nn_add _ _ (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone _))
      (O.nn_mul _ _ (RatModel.nn_cast K O.toCone 108) (RatModel.nn_cast K O.toCone _))) hZv
  have hB := WeightedCS.le_mul_both' K O.toCone _ _ _ _ hHn hS'n hH hSZ
  exact le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) hB

end Gen

end ForceAgmon

#print axioms ForceAgmon.ble_le
#print axioms ForceAgmon.gt_of_ble_false
#print axioms ForceAgmon.mem_filter_inv
#print axioms ForceAgmon.pw_filter
#print axioms ForceAgmon.lsum_split
#print axioms ForceAgmon.lsum_congr_mem
#print axioms ForceAgmon.munu
#print axioms ForceAgmon.mu_le
#print axioms ForceAgmon.nu_sum
#print axioms ForceAgmon.force_agmon
