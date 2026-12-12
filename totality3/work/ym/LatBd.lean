/-
  ym/LatBd — T45C-g7d step 6a: certified bounds for the half polynomial A of WSplit and for its reflection.
  In the polynomial model haarGen of (G, h) on the links of the box, A has the same values as A₂, in which the
  scale 1/N is moved onto each plaquette (each 1/N Re tr U_p is a code with |·| ≤ 1, GapWilson.bd_wq), and θA has
  the same values as B₂, the sum of the mirrored plaquettes (WSplit.tA_refl, sA_refl).  Both get a certified bound bA
  that does not depend on the truncation order.
    bd_ev, bd_nil, bd_mpSum            bounds from values, of the empty code and of sums
    bd_plaq                            |1/N Re tr U_p| ≤ 1 for the plaquettes of the box in index form
    TPk, SPk, P3 bounds                the scaled time-like and space-like parts
    At2, A2, Bt2, B2                   the scaled A and the mirrored sum
    ev_A2, ev_B2                       A₂ ≡ A, B₂ ≡ A ∘ θ (values at every point)
    bd_A2, bd_B2                       |A₂|, |B₂| ≤ bA
  Lean 4 core only, no axioms.
-/
import ym.LatVars
import ym.GapWilson
import ym.ExpProdTail

namespace LatBd

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing HaarGenP HaarGenI PlaqEv LatPlaq LatEv TorusSh
  WSplit SiteSum

/-! ## nonnegative rationals -/

theorem nn_add {a b : Q} (ha : ratO.le ratR.zero a) (hb : ratO.le ratR.zero b) : ratO.le ratR.zero (ratR.add a b) :=
  ExpProdTail.nn_add ratR ratO ha hb

theorem sF_nn {A : Type} (f : A → Q) (hf : ∀ x, ratO.le ratR.zero (f x)) : ∀ l : List A, ratO.le ratR.zero (sF f l)
  | [] => ratO.le_refl _
  | x :: l => nn_add (hf x) (sF_nn f hf l)

theorem hq_le (b : Q) (hb : ratO.le ratR.zero b) : ratO.le (ratR.mul hq b) b := by
  have h0 : ratO.le ratR.zero (ratR.mul hq b) := by
    have s := ExpProdTail.mul_le_l ratR ratO hq HaarGenE.half_nn hb
    rw [show ratR.mul hq ratR.zero = ratR.zero by generalize hq = x; lib_ring] at s
    exact s
  have s := ExpProdTail.le_add_r ratR ratO (ratR.mul hq b) h0
  have e : ratR.add (ratR.mul hq b) (ratR.mul hq b) = b := by
    rw [show ratR.add (ratR.mul hq b) (ratR.mul hq b) = ratR.mul (ratR.add hq hq) b by generalize hq = x; lib_ring, hq_two]
    lib_ring
  rw [e] at s
  exact s

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-! ## bounds in the polynomial model -/

theorem bd_ev (H : Nat) (a : Q) (X Y : MP) (e : ∀ ρ, evP ρ X = evP ρ Y)
    (hX : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) a X) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) a Y :=
  BoundE.bd_ext ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) a X Y
    (fun c => (show evP (HaarGenI.valOf (2 * G.N * G.N) c) X = evP (HaarGenI.valOf (2 * G.N * G.N) c) Y from e _)) hX

theorem bd_nil (H : Nat) (a : Q) (ha : ratO.le ratR.zero a) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) a [] :=
  bd_ev G h hh H a (mpC ratR.zero) [] (fun ρ => evP_C ρ ratR.zero)
    (BoundE.bd_zero ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) a ha)

theorem bd_mpSum (H : Nat) (bf : MP → Q) : ∀ l : List MP,
    (∀ x, x ∈ l → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (bf x) x) →
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (sF bf l) (mpSum l)
  | [], _ => bd_nil G h hh H _ (ratO.le_refl _)
  | x :: l, hl => BoundE.bd_add ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) _ _ x (mpSum l)
      (hl x (List.Mem.head _)) (bd_mpSum H bf l (fun y hy => hl y (List.Mem.tail _ hy)))

theorem bd_range (H : Nat) (b : Q) (n : Nat) (f : Nat → MP)
    (hf : ∀ k, k < n → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) b (f k)) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (ExpProdE.sumR ratR (fun _ => b) n)
      (mpSum ((List.range n).map f)) := by
  have s := bd_mpSum G h hh H (fun _ => b) _ (fun x hx => by
    obtain ⟨k, hk, ek⟩ := TorusRefl.mem_map_inv f x _ hx
    rw [ek]; exact hf k (TorusRefl.mem_range' hk))
  rw [sF_map, sF_range] at s
  exact s

theorem bd_cond (H : Nat) (a : Q) (c : Bool) (X Y : MP)
    (hX : c = true → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) a X)
    (hY : c = false → BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) a Y) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) a (cond c X Y) := by
  cases c
  · exact hY rfl
  · exact hX rfl

include hh in
/-- **one scaled plaquette of the box is bounded by 1** -/
theorem bd_plaq (H : Nat) (hN : 0 < G.N) (a b c d : Nat) (ha : a < nLinks H) (hb : b < nLinks H) (hc : c < nLinks H)
    (hd : d < nLinks H) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one
      (mpScale (kW G.N) [] (reTr G.N (plaqCM G.N (cmVar G.N (a * (2 * G.N * G.N))) (cmVar G.N (b * (2 * G.N * G.N)))
        (cmVar G.N (c * (2 * G.N * G.N))) (cmVar G.N (d * (2 * G.N * G.N)))))) :=
  bd_ev G h hh H _ _ _ (fun ρ => by
      rw [ev_scale]
      exact WilsonMatch.wM_ev G.N hN ρ (a, b, c, d))
    (GapWilson.bd_wq G h hh H hN (a, b, c, d) ⟨ha, hb, hc, hd⟩)

end

/-! ## the scaled parts -/

def TPk (N H t c1 c2 c3 : Nat) : MP :=
  mpSum [mpScale (kW N) [] (Tq N H t c1 c2 c3 1 (nxt H c1) c2 c3), mpScale (kW N) [] (Tq N H t c1 c2 c3 2 c1 (nxt H c2) c3),
    mpScale (kW N) [] (Tq N H t c1 c2 c3 3 c1 c2 (nxt H c3))]

def SPk (N H t c1 c2 c3 : Nat) : MP :=
  mpSum [mpScale (kW N) [] (Sq N H t c1 c2 c3 1 2 (nxt H c1) c2 c3 c1 (nxt H c2) c3),
    mpScale (kW N) [] (Sq N H t c1 c2 c3 1 3 (nxt H c1) c2 c3 c1 c2 (nxt H c3)),
    mpScale (kW N) [] (Sq N H t c1 c2 c3 2 3 c1 (nxt H c2) c3 c1 c2 (nxt H c3))]

theorem ev_TPk (N H t c1 c2 c3 : Nat) (ρ : Nat → Q) :
    evP ρ (TPk N H t c1 c2 c3) = ratR.mul (kW N) (evP ρ (TP N H t c1 c2 c3)) := by
  unfold TPk TP
  rw [ev3, ev3, ev_scale, ev_scale, ev_scale]
  generalize evP ρ (Tq N H t c1 c2 c3 1 (nxt H c1) c2 c3) = x1
  generalize evP ρ (Tq N H t c1 c2 c3 2 c1 (nxt H c2) c3) = x2
  generalize evP ρ (Tq N H t c1 c2 c3 3 c1 c2 (nxt H c3)) = x3
  generalize kW N = k
  lib_ring

theorem ev_SPk (N H t c1 c2 c3 : Nat) (ρ : Nat → Q) :
    evP ρ (SPk N H t c1 c2 c3) = ratR.mul (kW N) (evP ρ (SP N H t c1 c2 c3)) := by
  unfold SPk SP
  rw [ev3, ev3, ev_scale, ev_scale, ev_scale]
  generalize evP ρ (Sq N H t c1 c2 c3 1 2 (nxt H c1) c2 c3 c1 (nxt H c2) c3) = x1
  generalize evP ρ (Sq N H t c1 c2 c3 1 3 (nxt H c1) c2 c3 c1 c2 (nxt H c3)) = x2
  generalize evP ρ (Sq N H t c1 c2 c3 2 3 c1 (nxt H c2) c3 c1 c2 (nxt H c3)) = x3
  generalize kW N = k
  lib_ring

theorem S3_smul (H : Nat) (k : Q) (f : Nat → Nat → Nat → Q) :
    S3 H (fun c1 c2 c3 => ratR.mul k (f c1 c2 c3)) = ratR.mul k (S3 H f) := by
  unfold S3
  rw [← ExpProdE.sumR_smul]
  refine ExpProdE.sumR_ext ratR _ _ (fun c1 => ?_) _
  rw [← ExpProdE.sumR_smul]
  refine ExpProdE.sumR_ext ratR _ _ (fun c2 => ?_) _
  rw [← ExpProdE.sumR_smul]

theorem ev_P3T (N H t : Nat) (ρ : Nat → Q) : evP ρ (P3 H (TPk N H t)) = ratR.mul (kW N) (Tv N H ρ t) := by
  rw [ev_P3]
  unfold Tv
  rw [← S3_smul]
  exact S3_ext H _ _ (fun c1 c2 c3 _ _ _ => ev_TPk N H t c1 c2 c3 ρ)

theorem ev_P3S (N H t : Nat) (ρ : Nat → Q) : evP ρ (P3 H (SPk N H t)) = ratR.mul (kW N) (Sv N H ρ t) := by
  rw [ev_P3]
  unfold Sv
  rw [← S3_smul]
  exact S3_ext H _ _ (fun c1 c2 c3 _ _ _ => ev_SPk N H t c1 c2 c3 ρ)

/-- the scaled A at time t -/
def At2 (N H t : Nat) : MP :=
  mpAdd (cond (Nat.blt t H) (P3 H (TPk N H t)) [])
    (cond (onPl H t) (mpScale hq [] (P3 H (SPk N H t))) (cond (Nat.blt t H) (P3 H (SPk N H t)) []))

/-- the mirrored sum at time m -/
def Bt2 (N H m : Nat) : MP :=
  mpAdd (cond (Nat.blt m H) [] (P3 H (TPk N H m)))
    (cond (onPl H m) (mpScale hq [] (P3 H (SPk N H m))) (cond (Nat.blt m H) [] (P3 H (SPk N H m))))

def A2 (N H : Nat) : MP := mpSum ((List.range (2 * H)).map fun t => At2 N H t)
def B2 (N H : Nat) : MP := mpSum ((List.range (2 * H)).map fun m => Bt2 N H m)

theorem mixA (k T S z : Q) : ∀ b1 b2 : Bool,
    ratR.add (cond b1 (ratR.mul k T) ratR.zero) (cond b2 (ratR.mul z (ratR.mul k S)) (cond b1 (ratR.mul k S) ratR.zero)) =
      ratR.mul k (ratR.add (cond b1 T ratR.zero) (cond b2 (ratR.mul z S) (cond b1 S ratR.zero)))
  | false, false => by show ratR.add ratR.zero ratR.zero = ratR.mul k (ratR.add ratR.zero ratR.zero); lib_ring
  | false, true => by
    show ratR.add ratR.zero (ratR.mul z (ratR.mul k S)) = ratR.mul k (ratR.add ratR.zero (ratR.mul z S)); lib_ring
  | true, false => by show ratR.add (ratR.mul k T) (ratR.mul k S) = ratR.mul k (ratR.add T S); lib_ring
  | true, true => by
    show ratR.add (ratR.mul k T) (ratR.mul z (ratR.mul k S)) = ratR.mul k (ratR.add T (ratR.mul z S)); lib_ring

theorem mixB (k T S z : Q) : ∀ b1 b2 : Bool,
    ratR.add (cond b1 ratR.zero (ratR.mul k T)) (cond b2 (ratR.mul z (ratR.mul k S)) (cond b1 ratR.zero (ratR.mul k S))) =
      ratR.mul k (ratR.add (cond b1 ratR.zero T) (cond b2 (ratR.mul z S) (cond b1 ratR.zero S)))
  | false, false => by show ratR.add (ratR.mul k T) (ratR.mul k S) = ratR.mul k (ratR.add T S); lib_ring
  | false, true => by
    show ratR.add (ratR.mul k T) (ratR.mul z (ratR.mul k S)) = ratR.mul k (ratR.add T (ratR.mul z S)); lib_ring
  | true, false => by show ratR.add ratR.zero ratR.zero = ratR.mul k (ratR.add ratR.zero ratR.zero); lib_ring
  | true, true => by
    show ratR.add ratR.zero (ratR.mul z (ratR.mul k S)) = ratR.mul k (ratR.add ratR.zero (ratR.mul z S)); lib_ring

theorem ev_At2 (N H t : Nat) (ρ : Nat → Q) :
    evP ρ (At2 N H t) = ratR.mul (kW N) (ratR.add (tA N H ρ t) (sA N H ρ t)) := by
  unfold At2 tA sA
  rw [evP_add, ev_cond, ev_cond, ev_cond, ev_scale, ev_P3T, ev_P3S]
  exact mixA _ _ _ _ _ _

theorem ev_Bt2 (N H m : Nat) (ρ : Nat → Q) :
    evP ρ (Bt2 N H m) = ratR.mul (kW N) (ratR.add (cond (Nat.blt m H) ratR.zero (Tv N H ρ m))
      (cond (onPl H m) (ratR.mul hq (Sv N H ρ m)) (cond (Nat.blt m H) ratR.zero (Sv N H ρ m)))) := by
  unfold Bt2
  rw [evP_add, ev_cond, ev_cond, ev_cond, ev_scale, ev_P3T, ev_P3S]
  exact mixB _ _ _ _ _ _

theorem ev_range (ρ : Nat → Q) (n : Nat) (f : Nat → MP) :
    evP ρ (mpSum ((List.range n).map f)) = ExpProdE.sumR ratR (fun k => evP ρ (f k)) n := by
  rw [ev_sum, sF_map, sF_range]

/-- **A₂ has the values of A** -/
theorem ev_A2 (N H : Nat) (ρ : Nat → Q) : evP ρ (A2 N H) = evP ρ (Apoly N H) := by
  unfold A2
  rw [ev_range, ev_A, ← ExpProdE.sumR_smul]
  exact ExpProdE.sumR_ext ratR _ _ (fun t => ev_At2 N H t ρ) _

/-- **B₂ has the values of A at the reflected point** -/
theorem ev_B2 (N H : Nat) (ρ : Nat → Q) : evP ρ (B2 N H) = evP (ρL N H ρ) (Apoly N H) := by
  unfold B2
  rw [ev_range, ev_A, ExpProdE.sumR_add, tA_refl, sA_refl, ← ExpProdE.sumR_add, ← ExpProdE.sumR_smul]
  exact ExpProdE.sumR_ext ratR _ _ (fun m => ev_Bt2 N H m ρ) _

/-! ## the bounds -/

/-- the bound of one scaled part P3 -/
def b3 : Q := ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero))

def bP3 (H : Nat) : Q :=
  ExpProdE.sumR ratR (fun _ => ExpProdE.sumR ratR (fun _ => ExpProdE.sumR ratR (fun _ => b3) (2 * H)) (2 * H)) (2 * H)

/-- the bound of A₂ and B₂ -/
def bA (H : Nat) : Q := ExpProdE.sumR ratR (fun _ => ratR.add (bP3 H) (bP3 H)) (2 * H)

theorem b3_nn : ratO.le ratR.zero b3 :=
  nn_add RatORing.one_nn (nn_add RatORing.one_nn (nn_add RatORing.one_nn (ratO.le_refl _)))

theorem bP3_nn (H : Nat) : ratO.le ratR.zero (bP3 H) :=
  ExpProdTail.sumR_nn ratR ratO _ (fun _ => ExpProdTail.sumR_nn ratR ratO _
    (fun _ => ExpProdTail.sumR_nn ratR ratO _ (fun _ => b3_nn) _) _) _

theorem bA_nn (H : Nat) : ratO.le ratR.zero (bA H) :=
  ExpProdTail.sumR_nn ratR ratO _ (fun _ => nn_add (bP3_nn H) (bP3_nn H)) _

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

theorem lnk (H t c1 c2 c3 μ : Nat) (ht : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H) (h3 : c3 < 2 * H) (hμ : μ < 4) :
    TorusRefl.idxL H t c1 c2 c3 μ < nLinks H := by
  rw [LatSides.nLinks_eq]; exact LatSides.idx_lt H t c1 c2 c3 μ ht h1 h2 h3 hμ

include hh in
theorem bd_TPk (H : Nat) (hN : 0 < G.N) (t c1 c2 c3 : Nat) (ht : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H)
    (h3 : c3 < 2 * H) : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) b3 (TPk G.N H t c1 c2 c3) := by
  have nt := nxt_lt H t ht
  have n1 := nxt_lt H c1 h1
  have n2 := nxt_lt H c2 h2
  have n3 := nxt_lt H c3 h3
  refine BoundE.bd_add ratR ratO _ _ _ _ _ (bd_plaq G h hh H hN _ _ _ _ (lnk H _ _ _ _ _ ht h1 h2 h3 (by decide))
    (lnk H _ _ _ _ _ nt h1 h2 h3 (by decide)) (lnk H _ _ _ _ _ ht n1 h2 h3 (by decide)) (lnk H _ _ _ _ _ ht h1 h2 h3 (by decide)))
    (BoundE.bd_add ratR ratO _ _ _ _ _ (bd_plaq G h hh H hN _ _ _ _ (lnk H _ _ _ _ _ ht h1 h2 h3 (by decide))
      (lnk H _ _ _ _ _ nt h1 h2 h3 (by decide)) (lnk H _ _ _ _ _ ht h1 n2 h3 (by decide)) (lnk H _ _ _ _ _ ht h1 h2 h3 (by decide)))
    (BoundE.bd_add ratR ratO _ _ _ _ _ (bd_plaq G h hh H hN _ _ _ _ (lnk H _ _ _ _ _ ht h1 h2 h3 (by decide))
      (lnk H _ _ _ _ _ nt h1 h2 h3 (by decide)) (lnk H _ _ _ _ _ ht h1 h2 n3 (by decide)) (lnk H _ _ _ _ _ ht h1 h2 h3 (by decide)))
      (bd_nil G h hh H _ (ratO.le_refl _))))

include hh in
theorem bd_SPk (H : Nat) (hN : 0 < G.N) (t c1 c2 c3 : Nat) (ht : t < 2 * H) (h1 : c1 < 2 * H) (h2 : c2 < 2 * H)
    (h3 : c3 < 2 * H) : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) b3 (SPk G.N H t c1 c2 c3) := by
  have n1 := nxt_lt H c1 h1
  have n2 := nxt_lt H c2 h2
  have n3 := nxt_lt H c3 h3
  refine BoundE.bd_add ratR ratO _ _ _ _ _ (bd_plaq G h hh H hN _ _ _ _ (lnk H _ _ _ _ _ ht h1 h2 h3 (by decide))
    (lnk H _ _ _ _ _ ht n1 h2 h3 (by decide)) (lnk H _ _ _ _ _ ht h1 n2 h3 (by decide)) (lnk H _ _ _ _ _ ht h1 h2 h3 (by decide)))
    (BoundE.bd_add ratR ratO _ _ _ _ _ (bd_plaq G h hh H hN _ _ _ _ (lnk H _ _ _ _ _ ht h1 h2 h3 (by decide))
      (lnk H _ _ _ _ _ ht n1 h2 h3 (by decide)) (lnk H _ _ _ _ _ ht h1 h2 n3 (by decide)) (lnk H _ _ _ _ _ ht h1 h2 h3 (by decide)))
    (BoundE.bd_add ratR ratO _ _ _ _ _ (bd_plaq G h hh H hN _ _ _ _ (lnk H _ _ _ _ _ ht h1 h2 h3 (by decide))
      (lnk H _ _ _ _ _ ht h1 n2 h3 (by decide)) (lnk H _ _ _ _ _ ht h1 h2 n3 (by decide)) (lnk H _ _ _ _ _ ht h1 h2 h3 (by decide)))
      (bd_nil G h hh H _ (ratO.le_refl _))))

theorem bd_P3 (H : Nat) (f : Nat → Nat → Nat → MP)
    (hf : ∀ c1 c2 c3, c1 < 2 * H → c2 < 2 * H → c3 < 2 * H →
      BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) b3 (f c1 c2 c3)) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (bP3 H) (P3 H f) :=
  bd_range G h hh H _ _ _ (fun c1 h1 => bd_range G h hh H _ _ _ (fun c2 h2 => bd_range G h hh H _ _ _
    (fun c3 h3 => hf c1 c2 c3 h1 h2 h3)))

include hh in
theorem bd_At2 (H : Nat) (hN : 0 < G.N) (t : Nat) (ht : t < 2 * H) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (ratR.add (bP3 H) (bP3 H)) (At2 G.N H t) := by
  have bT := bd_P3 G h hh H _ (fun c1 c2 c3 h1 h2 h3 => bd_TPk G h hh H hN t c1 c2 c3 ht h1 h2 h3)
  have bS := bd_P3 G h hh H _ (fun c1 c2 c3 h1 h2 h3 => bd_SPk G h hh H hN t c1 c2 c3 ht h1 h2 h3)
  have bH : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (bP3 H) (mpScale hq [] (P3 H (SPk G.N H t))) := by
    have s := BoundE.bd_scale ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) hq (bP3 H) _ HaarGenE.half_nn bS
    refine BoundE.bd_mono ratR ratO _ _ _ _ (hq_le _ (bP3_nn H)) (bd_ev G h hh H _ _ _ (fun ρ => ?_) s)
    show evP ρ (mpMul (mpC hq) _) = _
    rw [evP_mul, evP_C, ev_scale]
    all_goals rfl
  unfold At2
  exact BoundE.bd_add ratR ratO _ _ _ _ _
    (bd_cond G h hh H _ _ _ _ (fun _ => bT) (fun _ => bd_nil G h hh H _ (bP3_nn H)))
    (bd_cond G h hh H _ _ _ _ (fun _ => bH)
      (fun _ => bd_cond G h hh H _ _ _ _ (fun _ => bS) (fun _ => bd_nil G h hh H _ (bP3_nn H))))

include hh in
theorem bd_Bt2 (H : Nat) (hN : 0 < G.N) (m : Nat) (hm : m < 2 * H) :
    BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (ratR.add (bP3 H) (bP3 H)) (Bt2 G.N H m) := by
  have bT := bd_P3 G h hh H _ (fun c1 c2 c3 h1 h2 h3 => bd_TPk G h hh H hN m c1 c2 c3 hm h1 h2 h3)
  have bS := bd_P3 G h hh H _ (fun c1 c2 c3 h1 h2 h3 => bd_SPk G h hh H hN m c1 c2 c3 hm h1 h2 h3)
  have bH : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (bP3 H) (mpScale hq [] (P3 H (SPk G.N H m))) := by
    have s := BoundE.bd_scale ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) hq (bP3 H) _ HaarGenE.half_nn bS
    refine BoundE.bd_mono ratR ratO _ _ _ _ (hq_le _ (bP3_nn H)) (bd_ev G h hh H _ _ _ (fun ρ => ?_) s)
    show evP ρ (mpMul (mpC hq) _) = _
    rw [evP_mul, evP_C, ev_scale]
    all_goals rfl
  unfold Bt2
  exact BoundE.bd_add ratR ratO _ _ _ _ _
    (bd_cond G h hh H _ _ _ _ (fun _ => bd_nil G h hh H _ (bP3_nn H)) (fun _ => bT))
    (bd_cond G h hh H _ _ _ _ (fun _ => bH)
      (fun _ => bd_cond G h hh H _ _ _ _ (fun _ => bd_nil G h hh H _ (bP3_nn H)) (fun _ => bS)))

include hh in
/-- **|A₂| ≤ bA** -/
theorem bd_A2 (H : Nat) (hN : 0 < G.N) : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (bA H) (A2 G.N H) := by
  exact bd_range G h hh H _ (2 * H) _ (fun t ht => bd_At2 G h hh H hN t ht)

include hh in
/-- **|B₂| ≤ bA** -/
theorem bd_B2 (H : Nat) (hN : 0 < G.N) : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (bA H) (B2 G.N H) := by
  exact bd_range G h hh H _ (2 * H) _ (fun m hm => bd_Bt2 G h hh H hN m hm)

end

end LatBd

#print axioms LatBd.nn_add
#print axioms LatBd.sF_nn
#print axioms LatBd.hq_le
#print axioms LatBd.bd_ev
#print axioms LatBd.bd_nil
#print axioms LatBd.bd_mpSum
#print axioms LatBd.bd_range
#print axioms LatBd.bd_cond
#print axioms LatBd.bd_plaq
#print axioms LatBd.ev_TPk
#print axioms LatBd.ev_SPk
#print axioms LatBd.S3_smul
#print axioms LatBd.ev_P3T
#print axioms LatBd.ev_P3S
#print axioms LatBd.mixA
#print axioms LatBd.mixB
#print axioms LatBd.ev_At2
#print axioms LatBd.ev_Bt2
#print axioms LatBd.ev_range
#print axioms LatBd.ev_A2
#print axioms LatBd.ev_B2
#print axioms LatBd.b3_nn
#print axioms LatBd.bP3_nn
#print axioms LatBd.bA_nn
#print axioms LatBd.lnk
#print axioms LatBd.bd_TPk
#print axioms LatBd.bd_SPk
#print axioms LatBd.bd_P3
#print axioms LatBd.bd_At2
#print axioms LatBd.bd_Bt2
#print axioms LatBd.bd_A2
#print axioms LatBd.bd_B2
