/-
  ns/Half2Gram.lean — T37 goal G795cnB2-c5 (i) (the Gram sum for the two-dimensional basis): for a good list H
  (ns/HalfGram.Good: no mode equals another mode or its negative, nor its own negative) the basis
  ns/Basis2D.bE2 H with nb2 H = 2 |H| fields has
    sum_{h in H} ( |s(c)(h)|^2 + |s(c)(-h)|^2 ) = gsum2 H c = sum_j 2 |k-perp_j|^2 (c_{2j}^2 + c_{2j+1}^2),
  as ns/HalfGram.gram_eq for the three-dimensional basis.
    nq2, gsum2                      definitions
    supp_off2, s_off2               a field of bE2 t vanishes off +-t
    s_cons_other2, s_cons_at2       the value of s on h :: t
    gt2, gram2_eq                   the statement
  Lean 4 core plus ns/Half2Val, ns/HalfGram. Proofs by hand.
-/
import ns.Half2Val
import ns.HalfGram

namespace Half2Gram
open LibRat LibRing GalerkinQ DualSum CrossBasis FlatV HalfE HalfVal SfieldShift Basis2D Half2Val HalfGram

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The squared norm of the two terms of the mode h with coefficients c 0, c 1. -/
def nq2 (h : K3) (c : Nat → Q) : Q := M (qI (dot3 (spK h) (spK h))) (A (M (c 0) (c 0)) (M (c 1) (c 1)))

/-- The Gram sum. -/
def gsum2 : List K3 → (Nat → Q) → Q
  | [], _ => ratR.zero
  | h :: t, c => A (A (nq2 h c) (nq2 h c)) (gsum2 t (fun i => c (2 + i)))

/-- **A field of bE2 t vanishes at k when k is no mode of t nor its negative.** -/
theorem supp_off2 (k : K3) : ∀ (t : List K3), (∀ h, h ∈ t → (k = h → False) ∧ (k = kneg h → False)) →
    ∀ i, bE2 t i k = vz
  | [], _, _ => rfl
  | h :: _, ht, 0 => wv_off h (spK h) c1 k (ht h (List.Mem.head _)).1 (ht h (List.Mem.head _)).2
  | h :: _, ht, 1 => wv_off h (spK h) ci k (ht h (List.Mem.head _)).1 (ht h (List.Mem.head _)).2
  | _ :: t, ht, n + 2 => supp_off2 k t (fun h' hm => ht h' (List.Mem.tail _ hm)) n

theorem s_off2 (k : K3) (t : List K3) (ht : ∀ h, h ∈ t → (k = h → False) ∧ (k = kneg h → False))
    (c : Nat → Q) (n : Nat) : sfield (bE2 t) c n k = vz :=
  sfield_off (bE2 t) c k n (fun i _ => supp_off2 k t ht i)

/-- **On the tail the head contributes nothing.** -/
theorem s_cons_other2 (h : K3) (t : List K3) (c : Nat → Q) (k : K3) (p1 : k = h → False) (p2 : k = kneg h → False) :
    sfield (bE2 (h :: t)) c (nb2 (h :: t)) k = sfield (bE2 t) (fun i => c (2 + i)) (nb2 t) k := by
  show sfield (bE2 (h :: t)) c (2 + nb2 t) k = _
  rw [sfield_cons2, two_off h t c k p1 p2, vz_vadd]

/-- **At the head the tail contributes nothing.** -/
theorem s_cons_at2 (h : K3) (t : List K3) (c : Nat → Q) (k : K3)
    (hk : ∀ h', h' ∈ t → (k = h' → False) ∧ (k = kneg h' → False)) :
    sfield (bE2 (h :: t)) c (nb2 (h :: t)) k = sfield (bE2 (h :: t)) c 2 k := by
  show sfield (bE2 (h :: t)) c (2 + nb2 t) k = _
  rw [sfield_cons2, s_off2 k t hk, vadd_vz]

/-- The summand of the Gram sum over H. -/
def gt2 (H : List K3) (c : Nat → Q) (k : K3) : Q :=
  A (vnorm2 (sfield (bE2 H) c (nb2 H) k)) (vnorm2 (sfield (bE2 H) c (nb2 H) (kneg k)))

/-- **The Gram sum over a good list.** -/
theorem gram2_eq : ∀ (H : List K3), Good H → ∀ c : Nat → Q, lsumK (gt2 H c) H = gsum2 H c
  | [], _, _ => rfl
  | h :: t, hG, c => by
    obtain ⟨hd, hh, ht⟩ := hG
    have hconj := good_self (h :: t) ⟨hd, hh, ht⟩
    have tail : lsumK (gt2 (h :: t) c) t = lsumK (gt2 t (fun i => c (2 + i))) t := by
      apply lsumK_congr_mem
      intro k hk
      have q1 : k = h → False := fun e => (hd k hk).1 e.symm
      have q2 : k = kneg h → False := fun e => (hd k hk).2 (by rw [e, kneg_kneg])
      have q3 : kneg k = h → False := fun e => (hd k hk).2 e.symm
      have q4 : kneg k = kneg h → False := fun e => (hd k hk).1 (kneg_inj k h e).symm
      show A (vnorm2 (sfield (bE2 (h :: t)) c (nb2 (h :: t)) k)) (vnorm2 (sfield (bE2 (h :: t)) c (nb2 (h :: t)) (kneg k)))
        = A (vnorm2 (sfield (bE2 t) (fun i => c (2 + i)) (nb2 t) k))
          (vnorm2 (sfield (bE2 t) (fun i => c (2 + i)) (nb2 t) (kneg k)))
      rw [s_cons_other2 h t c k q1 q2, s_cons_other2 h t c (kneg k) q3 q4]
    have off_h : ∀ h', h' ∈ t → (h = h' → False) ∧ (h = kneg h' → False) := hd
    have off_nh : ∀ h', h' ∈ t → (kneg h = h' → False) ∧ (kneg h = kneg h' → False) := fun h' hm =>
      ⟨fun e => (hd h' hm).2 (by rw [← e, kneg_kneg]), fun e => (hd h' hm).1 (kneg_inj h h' e)⟩
    have head : gt2 (h :: t) c h = A (nq2 h c) (nq2 h c) := by
      show A (vnorm2 (sfield (bE2 (h :: t)) c (nb2 (h :: t)) h))
        (vnorm2 (sfield (bE2 (h :: t)) c (nb2 (h :: t)) (kneg h))) = _
      rw [s_cons_at2 h t c h off_h, s_cons_at2 h t c (kneg h) off_nh,
        ← SfieldLin.sfield_conj (bE2 (h :: t)) c 2 (fun i k _ => bE2_conj (h :: t) hconj i k) h,
        vnorm2_conj, norm2_at]
      all_goals rfl
    show A (gt2 (h :: t) c h) (lsumK (gt2 (h :: t) c) t) = A (A (nq2 h c) (nq2 h c)) (gsum2 t (fun i => c (2 + i)))
    rw [head, tail, gram2_eq t ht (fun i => c (2 + i))]

end Half2Gram

#print axioms Half2Gram.supp_off2
#print axioms Half2Gram.s_off2
#print axioms Half2Gram.s_cons_other2
#print axioms Half2Gram.s_cons_at2
#print axioms Half2Gram.gram2_eq
