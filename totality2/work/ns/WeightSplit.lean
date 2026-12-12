/-
  ns/WeightSplit.lean — T37 cycle 989 (goal G648, piece b1): weight sums for the two-scale force bound, over an ordered
  field. Modes kz_p ∈ ℤ³, nonzero, distinct on the list l, |kz_p|_∞ ≤ M + 1; cutoff R ≤ M; n_p = |kz_p|_∞.
    low_count   Σ_p [n_p ≤ R] ≤ (2R+1)³
    high_sum    Σ_p [n_p > R] n_p^{−4} ≤ 135/(R+1)
    s_split     Σ_p (if n_p ≤ R then c else n_p^{−4}) ≤ (2R+1)³·c + 135/(R+1)   for any c ≥ 0
  (S1 uses c ≥ n_p^{−2} on low modes, i.e. c = 1; S2 uses c = T^{−2}.)

  Lean 4 core plus ns/LatticeTail, ns/ForceUniform (lsum_norms, mem_map_inv, pw_map).
-/
import ns.LatticeTail
import ns.ForceUniform

namespace WeightSplit
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AbelCount LatticeStep LatticeSum ModeCount CubeCount
  LatticeBound LatticeTail ForceUniform GoodModesQ ForceSob

/-- the modes with |k|_∞ > R -/
def fltH (Rc : Nat) : List Mode → List Mode
  | [] => []
  | k :: l => cond (Nat.ble (nrm k) Rc) (fltH Rc l) (k :: fltH Rc l)

theorem mem_fltH (Rc : Nat) (x : Mode) : ∀ (l : List Mode), x ∈ fltH Rc l → x ∈ l ∧ Rc + 1 ≤ nrm x
  | [], h => nomatch h
  | k :: l, h => by
    have h' : x ∈ cond (Nat.ble (nrm k) Rc) (fltH Rc l) (k :: fltH Rc l) := h
    cases hb : Nat.ble (nrm k) Rc with
    | true =>
      rw [hb] at h'
      have r := mem_fltH Rc x l h'
      exact ⟨List.Mem.tail _ r.1, r.2⟩
    | false =>
      rw [hb] at h'
      have hk : Rc + 1 ≤ nrm k := by
        cases Nat.lt_or_ge Rc (nrm k) with
        | inl lt => exact lt
        | inr ge => exact absurd (Nat.ble_eq_true_of_le ge) (by rw [hb]; exact Bool.noConfusion)
      cases h' with
      | head => exact ⟨List.Mem.head _, hk⟩
      | tail _ h'' =>
        have r := mem_fltH Rc x l h''
        exact ⟨List.Mem.tail _ r.1, r.2⟩

theorem fltH_pw (Rc : Nat) : ∀ (l : List Mode), List.Pairwise (fun a b => a ≠ b) l →
    List.Pairwise (fun a b => a ≠ b) (fltH Rc l)
  | [], _ => List.Pairwise.nil
  | k :: l, hp => by
    cases hp with
    | cons hk hl =>
      show List.Pairwise _ (cond (Nat.ble (nrm k) Rc) (fltH Rc l) (k :: fltH Rc l))
      cases Nat.ble (nrm k) Rc with
      | true => exact fltH_pw Rc l hl
      | false => exact List.Pairwise.cons (fun y hy => hk y (mem_fltH Rc y l hy).1) (fltH_pw Rc l hl)

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

def lowB (Rc : Nat) (kz : I → Mode) (p : I) : Bool := Nat.ble (nrm (kz p)) Rc

theorem count_low (Rc : Nat) (kz : I → Mode) :
    ∀ (l : List I), lsum K (fun p => cond (lowB Rc kz p) K.one K.zero) l = castN K (cnt (norms (l.map kz)) Rc)
  | [] => rfl
  | p :: l => by
    show K.add (cond (Nat.ble (nrm (kz p)) Rc) K.one K.zero) (lsum K (fun p => cond (lowB Rc kz p) K.one K.zero) l)
      = castN K (cond (Nat.ble (nrm (kz p)) Rc) (cnt (norms (l.map kz)) Rc + 1) (cnt (norms (l.map kz)) Rc))
    rw [count_low Rc kz l]
    cases Nat.ble (nrm (kz p)) Rc with
    | true => rfl
    | false =>
      show K.add K.zero (castN K (cnt (norms (l.map kz)) Rc)) = castN K (cnt (norms (l.map kz)) Rc)
      lib_ring

theorem high_eq (Rc : Nat) (kz : I → Mode) (g : Nat → R) :
    ∀ (l : List I), lsum K (fun p => cond (lowB Rc kz p) K.zero (g (nrm (kz p)))) l = lsumN K g (norms (fltH Rc (l.map kz)))
  | [] => rfl
  | p :: l => by
    show K.add (cond (Nat.ble (nrm (kz p)) Rc) K.zero (g (nrm (kz p)))) (lsum K (fun p => cond (lowB Rc kz p) K.zero (g (nrm (kz p)))) l)
      = lsumN K g (norms (cond (Nat.ble (nrm (kz p)) Rc) (fltH Rc (l.map kz)) (kz p :: fltH Rc (l.map kz))))
    rw [high_eq Rc kz g l]
    cases Nat.ble (nrm (kz p)) Rc with
    | true =>
      show K.add K.zero (lsumN K g (norms (fltH Rc (l.map kz)))) = lsumN K g (norms (fltH Rc (l.map kz)))
      lib_ring
    | false => rfl

include mul_inv h10 in
/-- Σ_p (if n_p ≤ R then c else n_p^{−4}) ≤ (2R+1)³ c + 135/(R+1) -/
theorem s_split (Rc : Nat) (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (hRM : Rc ≤ M) (c : R) (hc : O.nn c) :
    Le K O.toCone (lsum K (fun p => cond (lowB Rc kz p) c (f4 K inv (nrm (kz p)))) l)
      (K.add (K.mul (castN K ((2 * Rc + 1) * ((2 * Rc + 1) * (2 * Rc + 1)))) c)
        (K.mul (castN K 135) (iv K inv (Rc + 1)))) := by
  have split : lsum K (fun p => cond (lowB Rc kz p) c (f4 K inv (nrm (kz p)))) l
      = K.add (K.mul (lsum K (fun p => cond (lowB Rc kz p) K.one K.zero) l) c)
          (lsum K (fun p => cond (lowB Rc kz p) K.zero (f4 K inv (nrm (kz p)))) l) := by
    rw [K.mul_comm _ c, ← lsum_mul_left, ← lsum_add]
    exact lsum_ext K _ _ (fun p => by
      show cond (lowB Rc kz p) c _ = K.add (K.mul c (cond (lowB Rc kz p) K.one K.zero)) (cond (lowB Rc kz p) K.zero _)
      cases lowB Rc kz p with
      | true => show c = K.add (K.mul c K.one) K.zero; lib_ring
      | false =>
        show f4 K inv (nrm (kz p)) = K.add (K.mul c K.zero) (f4 K inv (nrm (kz p)))
        lib_ring) l
  rw [split, count_low K Rc kz l, high_eq K Rc kz _ l]
  have hlow := RatModel.cast_mono K O.toCone _ _ (cnt_cube (l.map kz) (pw_map kz l hd) Rc)
  have t1 := le_mul_right' K O.toCone hlow hc
  have t2 := lattice_tail K O inv mul_inv h10 Rc (fltH Rc (l.map kz)) (fltH_pw Rc _ (pw_map kz l hd))
    (fun k hk => (mem_fltH Rc k _ hk).2) M
    (fun k hk => by
      have ⟨q, hq, e⟩ := mem_map_inv kz k l (mem_fltH Rc k _ hk).1
      rw [← e]; exact hM q hq) hRM
  exact le_add' K O.toCone _ _ _ _ t1 t2

end Gen

end WeightSplit

#print axioms WeightSplit.fltH_pw
#print axioms WeightSplit.count_low
#print axioms WeightSplit.high_eq
#print axioms WeightSplit.s_split
