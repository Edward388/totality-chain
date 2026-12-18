/-
  ym/BoxComp — T45C-g5 step g5-9c (iii), (iv): comparison of two periodic boxes.  Let X be an observable near the
  origin of the box of half size H (|X| ≤ 1, supported on one or two plaquettes whose base sites are within m of the
  origin) and X′ the same observable in the box of half size H + d.  If m + 2(Kk + 1) + 1 < H then the truncated
  Wilson expectations satisfy
      (1 − r) |⟨X′⟩_{H+d} − ⟨X⟩_H| ≤ 2 κ C s r^Kk,     r = 98 u,
  uniformly in H, d and the truncation order: the Cauchy property of the expectations along the boxes.
    SC         the strong-coupling constants as one hypothesis
    Ew         the masked expectation; ob an observable with its support
    near_full  in one box: full mask against near mask (ym/MaskFill)
    box_E      the near masks of the two boxes give equal expectations (ym/BoxProd, ym/NearMask)
    box_comp   **the comparison**
  Lean 4 core only, no axioms.
-/
import ym.NearMask
import ym.MaskFill

namespace BoxComp

open YMChain hiding Site sites up planes tsh
open LinkIntegral Closure Factor Seeds Reach Indep Poly HaarE HaarPolyE DupAlgHE LibRat LibRing HaarGenP
  Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing TorusSites TorusDeg TorusFar TorusSh WilsonMatch
  GapWilson BoxMap PlaqMap PlaqIdx BoxProd NearMask CauchyTorus

/-- the sum Σ_{k ≤ N} of the coefficients of the truncated weight -/
def eA (β : Q) (N : Nat) : Q := PowCertE.sumA ratR (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)

/-- the strong-coupling constants -/
structure SC (β : Q) (N : Nat) (m κ u x y : Q) : Prop where
  hβ : ratO.le ratR.zero β
  hmε : ratR.add m (eA β N) = ratR.one
  hm : ratO.le ratR.zero m
  hmne : m ≠ ratR.zero
  hm1 : ratO.le m ratR.one
  hκ1 : ratO.le ratR.one κ
  hκm : ratR.mul κ m = ratR.one
  hu0 : ratO.le ratR.zero u
  hu1 : ratO.le u ratR.one
  hx : ratO.le ratR.zero x
  hy : ratO.le ratR.zero y
  hsmall : ratO.le (ratR.mul (ratR.add (ratR.add (eA β N) (eA β N)) (ratR.mul (eA β N) (eA β N)))
    (pwR ratR (ratR.mul κ κ) (4 * 24 + 1))) (ratR.mul u x)
  hxy : ratO.le (ratR.mul x (pwR ratR (ratR.add ratR.one y) (4 * 24))) y

/-- the bound κ C s r^k -/
def Bk (Ds : Nat) (β : Q) (N : Nat) (κ u y : Q) (b s k : Nat) : Q :=
  ratR.mul (ratR.mul (ratR.mul κ (Cst ratR WSplit.hq (ratR.add ratR.one (eA β N)) κ y (Ds + 4 * 24)))
    (natR ratR s)) (pwR ratR (ratR.mul u (natR ratR b)) k)

/-- multiplying |X| ≤ T by 1 − r ≥ 0 -/
theorem scale_abs (c T B X : Q) (hc : ratO.le ratR.zero c) (h1 : ratO.le (ratR.neg T) X) (h2 : ratO.le X T)
    (hT : ratO.le (ratR.mul c T) B) : ratO.le (ratR.neg B) (ratR.mul c X) ∧ ratO.le (ratR.mul c X) B := by
  have a := ratO.mul_le_mul_right _ _ c h1 hc
  have b := ratO.mul_le_mul_right _ _ c h2 hc
  rw [ratR.mul_comm X c] at a b
  rw [ratR.mul_comm T c] at b
  rw [show ratR.mul (ratR.neg T) c = ratR.neg (ratR.mul c T) by lib_ring] at a
  exact ⟨ratO.le_trans _ _ _ (ChiBound.neg_le ratR ratO _ _ hT) a, ratO.le_trans _ _ _ b hT⟩

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

/-- the masked expectation in the box H with the truncated weights of order N -/
def Ew (H : Nat) (β : Q) (N : Nat) (M : List Bool) (X : MP) : Q :=
  OField.E ratR ratO WilsonZdE.ratF
    (ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (wt G h hh H (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) M X)
    (ZxE ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) (wt G h hh H (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1)) M (mpC oneQ))

/-- an observable of the box H: bound, support p, distance m of the support to the origin -/
structure Ob (Ds H m : Nat) (p : List Nat) (X : MP) : Prop where
  len : p.length = nLinks H
  deg : cnt ((PV H).map (fun r => touch r p)) ≤ Ds
  bd : BoundE.Bd ratR ratO (HaarGenE.haarGen G h hh (nLinks H)) ratR.one X
  dep : depOn (p.map nzb) ((HaarGenE.haarGen G h hh (nLinks H)).ev X)
  start : ∀ a : Site × (Dir × Dir), InBoxB H a.1 → touch (vecT (nLinks H) (quadOf H a)) p = true → dT H (m + 2) a.1 (o4 H)

/-- the full mask -/
def full (H : Nat) : List Bool := AreaUpper.tr (PV H).length

theorem PVl (H : Nat) : (PV H).length = (PL H).length := (PV_len H).trans (plen H)

theorem pos_PL (H : Nat) (hH : 0 < H) : 0 < (PL H).length := by
  have h2 : 0 < 2 * H := by rw [Nat.two_mul]; exact Nat.lt_of_lt_of_le hH (Nat.le_add_right _ _)
  have mp : memL (o4 H, (Dir.d0, Dir.d1)) (PL H) :=
    mem_cat_of blkP _ _ (sites H) (MemSite.mem_site H 0 0 0 0 h2 h2 h2 h2)
      (mem_map_of (fun pl => (o4 H, pl)) _ planes (Or.inl rfl))
  obtain ⟨i, hi, _⟩ := getA_ex p00 _ _ mp
  exact Nat.lt_of_le_of_lt (Nat.zero_le i) hi

include hh in
/-- **the full mask against the near mask in one box** -/
theorem near_full (hN : 0 < G.N) (H : Nat) (hH : 0 < H) (β : Q) (N : Nat) (m : Q) (κ u x y : Q) (sc : SC β N m κ u x y)
    {Ds : Nat} (mo : Nat) (p : List Nat) (X : MP) (ob : Ob G h hh Ds H mo p X) (Kk b s : Nat) (hb : b = 4 * 24 + 2)
    (hs : s = Ds * (b * b) + 1) (hr1 : ratO.le (ratR.mul u (natR ratR b)) ratR.one) :
    let c := ratR.add ratR.one (ratR.neg (ratR.mul u (natR ratR b)))
    let D := ratR.add (Ew G h hh H β N (full H) X) (ratR.neg (Ew G h hh H β N (mN H (mo + 2 * (Kk + 1))) X))
    ratO.le (ratR.neg (Bk Ds β N κ u y b s Kk)) (ratR.mul c D) ∧ ratO.le (ratR.mul c D) (Bk Ds β N κ u y b s Kk) := by
  intro c D
  have hl : (mN H (mo + 2 * (Kk + 1))).length = (PV H).length := (mN_len H _).trans (PVl H).symm
  have hle : leB (mN H (mo + 2 * (Kk + 1))) (full H) :=
    leB_of _ _ (hl.trans (AreaUpper.len_tr _).symm) (fun i hi => by
      cases Nat.lt_or_ge i (PV H).length with
      | inl g => exact nth_tr _ _ g
      | inr g => rw [nthB_ge _ i (by rw [hl]; exact g)] at hi; exact absurd hi Bool.noConfusion)
  have hball : ∀ i, nthB (ball (fun r => touch r p) (PV H) (Kk + 1)) i = true → nthB (mN H (mo + 2 * (Kk + 1))) i = true :=
    fun i hi => by
      cases Nat.lt_or_ge i (PV H).length with
      | inl g => exact ball_near H mo (Kk + 1) p ob.start i (by rw [← PVl H]; exact g) hi
      | inr g =>
        have lb : (ball (fun r => touch r p) (PV H) (Kk + 1)).length = (PV H).length :=
          iter_len (Vs (fun r => touch r p) (PV H)) (PV H).length (hV (fun r => touch r p) (PV H)) _ (AreaUpper.len_tr _) (Kk + 1)
        rw [nthB_ge _ i (by rw [lb]; exact g)] at hi
        exact absurd hi Bool.noConfusion
  have t := MaskFill.cauchy_M G h hh hN H β sc.hβ N Ds p ob.deg ob.len X ob.bd ob.dep m κ u x y sc.hmε sc.hm sc.hmne sc.hm1
    sc.hκ1 sc.hκm sc.hu0 sc.hu1 sc.hx sc.hy sc.hsmall sc.hxy (by rw [PVl H]; exact pos_PL H hH) Kk
    (mN H (mo + 2 * (Kk + 1))) (full H) hl hle hball b s hb hs hr1
  have hc : ratO.le ratR.zero c := by
    have a := ratO.add_le_add _ _ _ _ hr1 (ratO.le_refl (ratR.neg (ratR.mul u (natR ratR b))))
    rw [ratR.add_neg] at a
    exact a
  exact scale_abs c _ _ D hc t.1 t.2.1 t.2.2

/-- X and X′ are the same observable in the two boxes -/
def Same (H d : Nat) (X X' : MP) : Prop := ∀ ρ, evP ρ X' = evP (ρE G.N H d ρ) X

include hh in
/-- **the near masks of two boxes give equal expectations** -/
theorem box_E (hN : 0 < G.N) (H d : Nat) (β : Q) (N Dd : Nat) (hD : Dd + 1 < H) (X X' : MP)
    (hX : BlockDep.VarsIn (2 * G.N * G.N) (AreaUpper.tr (nLinks H)) X) (eX : Same G H d X X') :
    Ew G h hh (H + d) β N (mN (H + d) Dd) X' = Ew G h hh H β N (mN H Dd) X := by
  have hD' : Dd < H := Nat.lt_of_succ_lt hD
  obtain ⟨φ, hr, hinj, him⟩ := plaq_idx H d
  have z := fun (Y Y' : MP) hY eY => box_Z G h hh hN H d (ProdBridgeE.aT ratR ExpRat.cfQ β) (N + 1) φ hr hinj him
    (mN H Dd) (mN (H + d) Dd) (mN_len H Dd) (mN_len (H + d) Dd) (mN_cut H Dd hD)
    (fun i hi => mN_emb H d Dd hD' i (φ i) hi (hr i hi) (him i hi)) (mN_out H d Dd hD' φ hr him) Y Y' hY eY
  unfold Ew
  rw [z X X' hX eX, z (mpC oneQ) (mpC oneQ) (BlockDep.vi_C _ _ _) (fun ρ => (evP_C ρ oneQ).trans (evP_C _ oneQ).symm)]

include hh in
/-- **comparison of two periodic boxes** -/
theorem box_comp (hN : 0 < G.N) (H d : Nat) (β : Q) (N : Nat) (m : Q) (κ u x y : Q) (sc : SC β N m κ u x y)
    {Ds : Nat} (mo : Nat) (p p' : List Nat) (X X' : MP) (ob : Ob G h hh Ds H mo p X) (ob' : Ob G h hh Ds (H + d) mo p' X')
    (hX : BlockDep.VarsIn (2 * G.N * G.N) (AreaUpper.tr (nLinks H)) X) (eX : Same G H d X X')
    (Kk : Nat) (hK : mo + 2 * (Kk + 1) + 1 < H) (b s : Nat) (hb : b = 4 * 24 + 2)
    (hs : s = Ds * (b * b) + 1) (hr1 : ratO.le (ratR.mul u (natR ratR b)) ratR.one) :
    let c := ratR.add ratR.one (ratR.neg (ratR.mul u (natR ratR b)))
    let D := ratR.add (Ew G h hh (H + d) β N (full (H + d)) X') (ratR.neg (Ew G h hh H β N (full H) X))
    let B := Bk Ds β N κ u y b s Kk
    ratO.le (ratR.neg (ratR.add B B)) (ratR.mul c D) ∧ ratO.le (ratR.mul c D) (ratR.add B B) := by
  intro c D B
  have hH : 0 < H := Nat.lt_of_le_of_lt (Nat.zero_le _) hK
  have a1 := near_full G h hh hN H hH β N m κ u x y sc mo p X ob Kk b s hb hs hr1
  have a2 := near_full G h hh hN (H + d) (Nat.lt_of_lt_of_le hH (Nat.le_add_right _ _)) β N m κ u x y sc mo p' X' ob' Kk b s hb hs hr1
  have e := box_E G h hh hN H d β N (mo + 2 * (Kk + 1)) hK X X' hX eX
  have e1 : ratR.mul c D = ratR.add
      (ratR.mul c (ratR.add (Ew G h hh (H + d) β N (full (H + d)) X') (ratR.neg (Ew G h hh (H + d) β N (mN (H + d) (mo + 2 * (Kk + 1))) X'))))
      (ratR.neg (ratR.mul c (ratR.add (Ew G h hh H β N (full H) X) (ratR.neg (Ew G h hh H β N (mN H (mo + 2 * (Kk + 1))) X))))) := by
    rw [e]
    show ratR.mul c (ratR.add (Ew G h hh (H + d) β N (full (H + d)) X') (ratR.neg (Ew G h hh H β N (full H) X))) = _
    generalize Ew G h hh (H + d) β N (full (H + d)) X' = v1
    generalize Ew G h hh H β N (full H) X = v2
    generalize Ew G h hh H β N (mN H (mo + 2 * (Kk + 1))) X = v3
    generalize c = c'
    lib_ring
  rw [e1]
  have n1 := ChiBound.neg_le ratR ratO _ _ a1.1
  have n2 := ChiBound.neg_le ratR ratO _ _ a1.2
  rw [show ratR.neg (ratR.neg (Bk Ds β N κ u y b s Kk)) = B by
    show _ = Bk Ds β N κ u y b s Kk
    generalize Bk Ds β N κ u y b s Kk = t
    lib_ring] at n1
  constructor
  · rw [show ratR.neg (ratR.add B B) = ratR.add (ratR.neg B) (ratR.neg B) by
      generalize B = t
      lib_ring]
    exact ratO.add_le_add _ _ _ _ a2.1 n2
  · exact ratO.add_le_add _ _ _ _ a2.2 n1

end

end BoxComp

#print axioms BoxComp.scale_abs
#print axioms BoxComp.near_full
#print axioms BoxComp.box_E
#print axioms BoxComp.box_comp
