/-
  ns/HalfGram.lean — T37 goal NS-CN1c-9e4j (3e) (the Gram sum over the half-box list): for a list H of modes in
  which no mode equals another mode or its negative, nor its own negative (Good H), the basis ns/HalfE.bE H with
  nb H = 4 |H| fields has
    sum_{h in H} ( |s(c)(h)|^2 + |s(c)(-h)|^2 ) = gsum H c = sum_j 2 ( |e1|^2 (c0^2 + c1^2) + |e2|^2 (c2^2 + c3^2) )_j,
  the four coefficients of the j-th mode being c_{4j}, ..., c_{4j+3}. Induction on H with ns/SfieldShift.sfield_cons:
  the four terms of the head vanish on the tail (ns/HalfVal.four_off) and the tail vanishes at the head.
    nb, Good, gsum         definitions
    vz_vadd, kneg_inj      small facts
    supp_off, s_off        a field of bE t vanishes off ±t
    s_cons_other, s_cons_at, s_cons_neg   the value of s on h :: t
    lsumK_congr_mem        sums agree when the summands agree on the list
    gram_eq                the statement
  Lean 4 core plus ns/HalfVal, ns/SfieldShift. Proofs by hand.
-/
import ns.HalfVal
import ns.SfieldShift

namespace HalfGram
open LibRat LibRing GalerkinQ DualSum CrossBasis FlatV HalfE HalfVal SfieldShift

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- The number of basis fields on H: four per mode. -/
def nb : List K3 → Nat
  | [] => 0
  | _ :: t => 4 + nb t

/-- No mode of H equals another mode of H or its negative, nor its own negative. -/
def Good : List K3 → Prop
  | [] => True
  | h :: t => (∀ k, k ∈ t → (h = k → False) ∧ (h = kneg k → False)) ∧ (h = kneg h → False) ∧ Good t

/-- The squared norm of the four terms of the mode h with coefficients c 0, …, c 3. -/
def nq (h : K3) (c : Nat → Q) : Q :=
  A (M (qI (dot3 (HalfBasis.e1 h) (HalfBasis.e1 h))) (A (M (c 0) (c 0)) (M (c 1) (c 1))))
    (M (qI (dot3 (crossI h (HalfBasis.e1 h)) (crossI h (HalfBasis.e1 h)))) (A (M (c 2) (c 2)) (M (c 3) (c 3))))

/-- The Gram sum. -/
def gsum : List K3 → (Nat → Q) → Q
  | [], _ => ratR.zero
  | h :: t, c => A (A (nq h c) (nq h c)) (gsum t (fun i => c (4 + i)))

theorem vz_vadd (a : V) : vadd vz a = a := by
  have e : ∀ x : Q, A ratR.zero x = x := fun x => by lib_ring
  show (⟨⟨A ratR.zero a.x.re, A ratR.zero a.x.im⟩, ⟨A ratR.zero a.y.re, A ratR.zero a.y.im⟩,
      ⟨A ratR.zero a.z.re, A ratR.zero a.z.im⟩⟩ : V) = ⟨⟨a.x.re, a.x.im⟩, ⟨a.y.re, a.y.im⟩, ⟨a.z.re, a.z.im⟩⟩
  rw [e, e, e, e, e, e]

theorem kneg_inj (a b : K3) (h : kneg a = kneg b) : a = b := by
  have t := congrArg kneg h
  rw [kneg_kneg, kneg_kneg] at t
  exact t

/-- **A field of bE t vanishes at k when k is no mode of t nor its negative.** -/
theorem supp_off (k : K3) : ∀ (t : List K3), (∀ h, h ∈ t → (k = h → False) ∧ (k = kneg h → False)) →
    ∀ i, bE t i k = vz
  | [], _, _ => rfl
  | h :: _, ht, 0 => wv_off h (HalfBasis.e1 h) c1 k (ht h (List.Mem.head _)).1 (ht h (List.Mem.head _)).2
  | h :: _, ht, 1 => wv_off h (HalfBasis.e1 h) ci k (ht h (List.Mem.head _)).1 (ht h (List.Mem.head _)).2
  | h :: _, ht, 2 => wv_off h (crossI h (HalfBasis.e1 h)) c1 k (ht h (List.Mem.head _)).1 (ht h (List.Mem.head _)).2
  | h :: _, ht, 3 => wv_off h (crossI h (HalfBasis.e1 h)) ci k (ht h (List.Mem.head _)).1 (ht h (List.Mem.head _)).2
  | _ :: t, ht, n + 4 => supp_off k t (fun h' hm => ht h' (List.Mem.tail _ hm)) n

theorem s_off (k : K3) (t : List K3) (ht : ∀ h, h ∈ t → (k = h → False) ∧ (k = kneg h → False))
    (c : Nat → Q) (n : Nat) : sfield (bE t) c n k = vz :=
  sfield_off (bE t) c k n (fun i _ => supp_off k t ht i)

/-- **On the tail the head contributes nothing.** -/
theorem s_cons_other (h : K3) (t : List K3) (c : Nat → Q) (k : K3) (p1 : k = h → False) (p2 : k = kneg h → False) :
    sfield (bE (h :: t)) c (nb (h :: t)) k = sfield (bE t) (fun i => c (4 + i)) (nb t) k := by
  show sfield (bE (h :: t)) c (4 + nb t) k = _
  rw [sfield_cons, four_off h t c k p1 p2, vz_vadd]

/-- **At the head the tail contributes nothing.** -/
theorem s_cons_at (h : K3) (t : List K3) (c : Nat → Q) (k : K3)
    (hk : ∀ h', h' ∈ t → (k = h' → False) ∧ (k = kneg h' → False)) :
    sfield (bE (h :: t)) c (nb (h :: t)) k = sfield (bE (h :: t)) c 4 k := by
  show sfield (bE (h :: t)) c (4 + nb t) k = _
  rw [sfield_cons, s_off k t hk, vadd_vz]

theorem lsumK_congr_mem (F G : K3 → Q) : ∀ (l : List K3), (∀ k, k ∈ l → F k = G k) → lsumK F l = lsumK G l
  | [], _ => rfl
  | k :: l, h => by
    show A (F k) (lsumK F l) = A (G k) (lsumK G l)
    rw [h k (List.Mem.head _), lsumK_congr_mem F G l (fun k' hk => h k' (List.Mem.tail _ hk))]

/-- **In a good list no mode is its own negative.** -/
theorem good_self : ∀ (H : List K3), Good H → ∀ h', h' ∈ H → h' = kneg h' → False
  | [], _, _, hm => nomatch hm
  | _ :: t, hG, h', hm => by
    cases hm with
    | head => exact hG.2.1
    | tail _ hm' => exact good_self t hG.2.2 h' hm'

/-- The summand of the Gram sum over H. -/
def gt (H : List K3) (c : Nat → Q) (k : K3) : Q :=
  A (vnorm2 (sfield (bE H) c (nb H) k)) (vnorm2 (sfield (bE H) c (nb H) (kneg k)))

/-- **The Gram sum over the half-box list.** -/
theorem gram_eq : ∀ (H : List K3), Good H → ∀ c : Nat → Q, lsumK (gt H c) H = gsum H c
  | [], _, _ => rfl
  | h :: t, hG, c => by
    obtain ⟨hd, hh, ht⟩ := hG
    have hconj := good_self (h :: t) ⟨hd, hh, ht⟩
    -- the tail sum
    have tail : lsumK (gt (h :: t) c) t = lsumK (gt t (fun i => c (4 + i))) t := by
      apply lsumK_congr_mem
      intro k hk
      have q1 : k = h → False := fun e => (hd k hk).1 e.symm
      have q2 : k = kneg h → False := fun e => (hd k hk).2 (by rw [e, kneg_kneg])
      have q3 : kneg k = h → False := fun e => (hd k hk).2 e.symm
      have q4 : kneg k = kneg h → False := fun e => (hd k hk).1 (kneg_inj k h e).symm
      show A (vnorm2 (sfield (bE (h :: t)) c (nb (h :: t)) k)) (vnorm2 (sfield (bE (h :: t)) c (nb (h :: t)) (kneg k)))
        = A (vnorm2 (sfield (bE t) (fun i => c (4 + i)) (nb t) k)) (vnorm2 (sfield (bE t) (fun i => c (4 + i)) (nb t) (kneg k)))
      rw [s_cons_other h t c k q1 q2, s_cons_other h t c (kneg k) q3 q4]
    -- the head
    have off_h : ∀ h', h' ∈ t → (h = h' → False) ∧ (h = kneg h' → False) := hd
    have off_nh : ∀ h', h' ∈ t → (kneg h = h' → False) ∧ (kneg h = kneg h' → False) := fun h' hm =>
      ⟨fun e => (hd h' hm).2 (by rw [← e, kneg_kneg]), fun e => (hd h' hm).1 (kneg_inj h h' e)⟩
    have head : gt (h :: t) c h = A (nq h c) (nq h c) := by
      show A (vnorm2 (sfield (bE (h :: t)) c (nb (h :: t)) h)) (vnorm2 (sfield (bE (h :: t)) c (nb (h :: t)) (kneg h))) = _
      rw [s_cons_at h t c h off_h, s_cons_at h t c (kneg h) off_nh,
        ← SfieldLin.sfield_conj (bE (h :: t)) c 4 (fun i k _ => bE_conj (h :: t) hconj i k) h,
        vnorm2_conj, norm_at]
      all_goals rfl
    show A (gt (h :: t) c h) (lsumK (gt (h :: t) c) t) = A (A (nq h c) (nq h c)) (gsum t (fun i => c (4 + i)))
    rw [head, tail, gram_eq t ht (fun i => c (4 + i))]

end HalfGram

#print axioms HalfGram.nb
#print axioms HalfGram.Good
#print axioms HalfGram.nq
#print axioms HalfGram.gsum
#print axioms HalfGram.vz_vadd
#print axioms HalfGram.kneg_inj
#print axioms HalfGram.supp_off
#print axioms HalfGram.s_off
#print axioms HalfGram.s_cons_other
#print axioms HalfGram.s_cons_at
#print axioms HalfGram.lsumK_congr_mem
#print axioms HalfGram.good_self
#print axioms HalfGram.gt
#print axioms HalfGram.gram_eq
