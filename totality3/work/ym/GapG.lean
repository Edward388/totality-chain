/-
  ym/GapG — T45, cycle 56 (Lad2, any finite gauge group, any dimension): exponential clustering uniform in the volume.

  Original system: fields x ∈ cfgs els L, plaquette weights w_i = c₀ + f_i with m ≤ w_i ≤ 1, |f_i| ≤ ε, 0 ≤ c₀ ≤ 1,
  κ m = 1, 1 ≤ κ; observables U_p, U_q with |U| ≤ K₁ on the links of p resp. q (p, q share no link).
  Z_X = Σ_x X(x) Π_{i∈M} w_i(x)  (DupAlg.Zx).
  Hypotheses: every plaquette touches ≤ Dg plaquettes; ε̂ κ̂^{Dg+1} ≤ u x with ε̂ = ε + ε + ε², κ̂ = κ²;
  x(1+y)^Dg ≤ y; the ball of R closure steps around p contains no plaquette touching q.
    gap_G     −B Z_1² ≤ 2 (Z_{U_pU_q} Z_1 − Z_{U_p} Z_{U_q}) ≤ B Z_1²,   B = (2K₁)² κ̂^ŝ (1+y)^ŝ u^R
  i.e. |⟨U_pU_q⟩ − ⟨U_p⟩⟨U_q⟩| ≤ ½ B, decaying like u^R in the separation, uniformly in the volume — the
  strong-coupling mass gap for every finite gauge group (2I included), without GKS and without log Z.

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.DupAlg

namespace GapG

open YMChain GKS LinkIntegral LinkFactor MaskSum Closure Factor Seeds Count Indep PosRatio Expand Approx Poly Signed Dup DupAlg AreaG
  Join Reach

variable {R : Type} (K : DetChain.CRing R) {G : Type}

theorem depOn_add (S : List Bool) (F H : List G → R) (hF : depOn S F) (hH : depOn S H) :
    depOn S (fun c => K.add (F c) (H c)) := fun c c' h => by
  show K.add (F c) (H c) = K.add (F c') (H c'); rw [hF c c' h, hH c c' h]

theorem depOn_neg (S : List Bool) (F : List G → R) (hF : depOn S F) : depOn S (fun c => K.neg (F c)) :=
  fun c c' h => by show K.neg (F c) = K.neg (F c'); rw [hF c c' h]

theorem depOn_mul' (S : List Bool) (F H : List G → R) (hF : depOn S F) (hH : depOn S H) :
    depOn S (fun c => K.mul (F c) (H c)) := fun c c' h => by
  show K.mul (F c) (H c) = K.mul (F c') (H c'); rw [hF c c' h, hH c c' h]

theorem nzb_add (a b : Nat) : (nzb a || nzb b) = true → nzb (a + b) = true := by
  intro h
  cases a with
  | zero => cases b with
    | zero => exact absurd h (by decide)
    | succ b => rw [Nat.zero_add]; rfl
  | succ a => rw [Nat.succ_add]; rfl

theorem supp_zadd : ∀ p q : List Nat, p.length = q.length →
    leB (orB (p.map nzb) (q.map nzb)) ((zadd p q).map nzb)
  | [], [], _ => trivial
  | [], _ :: _, h => absurd h Nat.noConfusion
  | _ :: _, [], h => absurd h Nat.noConfusion
  | a :: p, b :: q, h => ⟨nzb_add a b, supp_zadd p q (Nat.succ.inj h)⟩

theorem prodW_congr (f g : Nat → List G → R) (h : ∀ i x, f i x = g i x) (x : List G) :
    ∀ (k : Nat) (M : List Bool), prodW K f k M x = prodW K g k M x
  | _, [] => rfl
  | k, b :: M => by
    show K.mul (if b = true then f k x else K.one) (prodW K f (k + 1) M x)
      = K.mul (if b = true then g k x else K.one) (prodW K g (k + 1) M x)
    rw [h, prodW_congr f g h x (k + 1) M]

variable (O : ORing K)

theorem bnd_add (a b α β : R) (ha : O.le (K.neg α) a ∧ O.le a α) (hb : O.le (K.neg β) b ∧ O.le b β) :
    O.le (K.neg (K.add α β)) (K.add a b) ∧ O.le (K.add a b) (K.add α β) := by
  rw [neg_add' K]
  exact ⟨O.add_le_add _ _ _ _ ha.1 hb.1, O.add_le_add _ _ _ _ ha.2 hb.2⟩

theorem bnd_neg (a α : R) (ha : O.le (K.neg α) a ∧ O.le a α) : O.le (K.neg α) (K.neg a) ∧ O.le (K.neg a) α := by
  have h1 := neg_le_neg K O _ _ ha.2
  have h2 := neg_le_neg K O _ _ ha.1
  rw [neg_neg' K] at h2
  exact ⟨h1, h2⟩

theorem bnd_unit (h1 : O.le K.zero K.one) (a : R) (ha0 : O.le K.zero a) (ha1 : O.le a K.one) :
    O.le (K.neg K.one) a ∧ O.le a K.one :=
  ⟨O.le_trans _ _ _ (le_of_neg O h1) ha0, ha1⟩
where
  le_of_neg (O : ORing K) (h1 : O.le K.zero K.one) : O.le (K.neg K.one) K.zero := by
    have := neg_le_neg K O _ _ h1
    have e : K.neg K.zero = K.zero := by have := K.add_neg K.zero; rw [K.zero_add] at this; exact this
    rw [e] at this; exact this

theorem wid (c0 a b : R) :
    K.add (K.mul c0 c0) (K.add (K.add (K.mul c0 a) (K.mul c0 b)) (K.mul a b)) = K.mul (K.add c0 a) (K.add c0 b) := by
  rw [K.distrib, DetChain.right_distrib, DetChain.right_distrib,
    K.add_assoc (K.mul c0 c0) (K.mul a c0) (K.add (K.mul c0 b) (K.mul a b)), K.mul_comm a c0,
    ← K.add_assoc (K.mul c0 a) (K.mul c0 b) (K.mul a b)]

/-- **Clustering for any finite gauge group** (uniform in the volume). -/
theorem gap_G (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (els : List G) (hels : 1 ≤ els.length)
    (L : Nat) (P : List (List Nat)) (hP : ∀ i, i < P.length → (nthL P i).length = L)
    (p q : List Nat) (hpL : p.length = L) (hqL : q.length = L) (hpq : disjN p q)
    (f : Nat → List G → R) (Up Uq : List G → R) (c0 m κ ε K1 u x y : R) (Dg Rr : Nat)
    (hfd : ∀ i, depOn (spP L P i) (f i)) (hUp : depOn (p.map nzb) Up) (hUq : depOn (q.map nzb) Uq)
    (hc0 : O.le K.zero c0) (hc1 : O.le c0 K.one) (hm : O.le K.zero m) (hm1 : O.le m K.one)
    (hκ1 : O.le K.one κ) (hκm : K.mul κ m = K.one)
    (hw : ∀ i x, O.le m (K.add c0 (f i x))) (hw1 : ∀ i x, O.le (K.add c0 (f i x)) K.one)
    (he : O.le K.zero ε) (hf : ∀ i x, O.le (K.neg ε) (f i x) ∧ O.le (f i x) ε)
    (hK1 : O.le K.zero K1) (hUpb : ∀ x, O.le (K.neg K1) (Up x) ∧ O.le (Up x) K1)
    (hUqb : ∀ x, O.le (K.neg K1) (Uq x) ∧ O.le (Uq x) K1)
    (hu0 : O.le K.zero u) (hu1 : O.le u K.one) (hx : O.le K.zero x) (hy : O.le K.zero y)
    (hdeg : ∀ r, memL r P → cnt (P.map (fun q' => touch q' r)) ≤ Dg)
    (hsmall : O.le (K.mul (K.add (K.add ε ε) (K.mul ε ε)) (pwR K (K.mul κ κ) (Dg + 1))) (K.mul u x))
    (hxy : O.le (K.mul x (pwR K (K.add K.one y) Dg)) y)
    (hfar : ∀ i, i < P.length → nthB (ball (fun r => touch r p) P Rr) i = true → touch (nthL P i) q = false)
    (M : List Bool) (hM : M.length = P.length) :
    let w : Nat → List G → R := fun i x => K.add c0 (f i x)
    let D := K.add (K.mul (Zx K els L w M (fun x => K.mul (Up x) (Uq x))) (Zx K els L w M (fun _ => K.one)))
      (K.neg (K.mul (Zx K els L w M Up) (Zx K els L w M Uq)))
    let s := cnt (P.map (fun r => touch r (zadd p q)))
    let B := K.mul (K.mul (K.mul (K.add K1 K1) (K.add K1 K1)) (pwR K (K.mul κ κ) s))
      (K.mul (pwR K (K.add K.one y) s) (pwR K u Rr))
    O.le (K.neg (K.mul B (K.mul (Zx K els L w M (fun _ => K.one)) (Zx K els L w M (fun _ => K.one))))) (K.add D D) ∧
      O.le (K.add D D) (K.mul B (K.mul (Zx K els L w M (fun _ => K.one)) (Zx K els L w M (fun _ => K.one)))) := by
  intro w D s B
  let fh : Nat → List (G × G) → R := fun i yy =>
    K.add (K.add (K.mul c0 (f i (fstL yy))) (K.mul c0 (f i (sndL yy)))) (K.mul (f i (fstL yy)) (f i (sndL yy)))
  let Fp : List (G × G) → R := fun yy => K.add (Up (fstL yy)) (K.neg (Up (sndL yy)))
  let Fq : List (G × G) → R := fun yy => K.add (Uq (fstL yy)) (K.neg (Uq (sndL yy)))
  let χh : List (G × G) → R := fun yy => K.mul (Fp yy) (Fq yy)
  have whd : ∀ i yy, K.add (K.mul c0 c0) (fh i yy) = What K w i yy := fun i yy => wid K c0 _ _
  -- dependence
  have hfd' : ∀ i, depOn (spP L P i) (fh i) := fun i =>
    depOn_add K _ _ _ (depOn_add K _ _ _
      (depOn_mul' K _ (fun _ => c0) _ (depOn_const _ _) (dep_fst _ _ (hfd i)))
      (depOn_mul' K _ (fun _ => c0) _ (depOn_const _ _) (dep_snd _ _ (hfd i))))
      (depOn_mul' K _ _ _ (dep_fst _ _ (hfd i)) (dep_snd _ _ (hfd i)))
  have hFp : depOn (p.map nzb) Fp := depOn_add K _ _ _ (dep_fst _ _ hUp) (depOn_neg K _ _ (dep_snd _ _ hUp))
  have hFq : depOn (q.map nzb) Fq := depOn_add K _ _ _ (dep_fst _ _ hUq) (depOn_neg K _ _ (dep_snd _ _ hUq))
  have hpn : (p.map nzb).length = (q.map nzb).length := (len_map' p).trans (hpL.trans (hqL.symm.trans (len_map' q).symm))
  have hχd : depOn ((zadd p q).map nzb) χh :=
    depOn_mono _ _ χh (supp_zadd p q (hpL.trans hqL.symm)) (depOn_mul K _ _ Fp Fq hpn hFp hFq)
  have hnL : (zadd p q).length = L := (AreaLower.len_zadd_le p q (by rw [hpL, hqL]; exact Nat.le_refl _)).trans hpL
  -- symmetry
  have hfs : ∀ i yy, fh i (swapL yy) = fh i yy := fun i yy => by
    show K.add (K.add (K.mul c0 (f i (fstL (swapL yy)))) (K.mul c0 (f i (sndL (swapL yy))))) (K.mul (f i (fstL (swapL yy))) (f i (sndL (swapL yy)))) = _
    rw [fst_swap, snd_swap, K.add_comm (K.mul c0 (f i (sndL yy))), K.mul_comm (f i (sndL yy))]
  have hFpa : ∀ yy, Fp (swapL yy) = K.neg (Fp yy) := fun yy => by
    show K.add (Up (fstL (swapL yy))) (K.neg (Up (sndL (swapL yy)))) = K.neg (K.add (Up (fstL yy)) (K.neg (Up (sndL yy))))
    rw [fst_swap, snd_swap, neg_add' K, neg_neg' K, K.add_comm]
  -- constants
  have hb1 : ∀ i x', O.le (K.neg K.one) (K.add c0 (f i x')) ∧ O.le (K.add c0 (f i x')) K.one := fun i x' =>
    bnd_unit K O h1 _ (O.le_trans _ _ _ hm (hw i x')) (hw1 i x')
  have hc0b := bnd_unit K O h1 c0 hc0 hc1
  have hfh : ∀ i yy, O.le (K.neg (K.add (K.add ε ε) (K.mul ε ε))) (fh i yy) ∧ O.le (fh i yy) (K.add (K.add ε ε) (K.mul ε ε)) := by
    intro i yy
    have a1 := bnd_mul K O _ _ _ _ h1 he hc0b (hf i (fstL yy))
    have a2 := bnd_mul K O _ _ _ _ h1 he hc0b (hf i (sndL yy))
    have a3 := bnd_mul K O _ _ _ _ he he (hf i (fstL yy)) (hf i (sndL yy))
    rw [K.one_mul] at a1 a2
    exact bnd_add K O _ _ _ _ (bnd_add K O _ _ _ _ a1 a2) a3
  have hwh : ∀ i yy, O.le (K.mul m m) (K.add (K.mul c0 c0) (fh i yy)) := fun i yy => by
    rw [whd]; exact Gap.mul_le_mul4 K O _ _ _ _ hm hm (O.le_trans _ _ _ hm (hw i _)) (hw i _) (hw i _)
  have hwh1 : ∀ i yy, O.le (K.add (K.mul c0 c0) (fh i yy)) K.one := fun i yy => by
    rw [whd]
    have := Gap.mul_le_mul4 K O _ _ _ _ (O.le_trans _ _ _ hm (hw i (fstL yy))) (O.le_trans _ _ _ hm (hw i (sndL yy))) h1
      (hw1 i _) (hw1 i _)
    rw [K.one_mul] at this; exact this
  have hκm' : K.mul (K.mul κ κ) (K.mul m m) = K.one := by
    rw [K.mul_assoc, ← K.mul_assoc κ m m, K.mul_comm κ m, K.mul_assoc m κ m, hκm, K.mul_comm m K.one, K.one_mul, hκm]
  have hFpb : ∀ yy, O.le (K.neg (K.add K1 K1)) (Fp yy) ∧ O.le (Fp yy) (K.add K1 K1) := fun yy =>
    bnd_add K O _ _ _ _ (hUpb _) (bnd_neg K O _ _ (hUpb _))
  have hFqb : ∀ yy, O.le (K.neg (K.add K1 K1)) (Fq yy) ∧ O.le (Fq yy) (K.add K1 K1) := fun yy =>
    bnd_add K O _ _ _ _ (hUqb _) (bnd_neg K O _ _ (hUqb _))
  have hK2 : O.le K.zero (K.add K1 K1) := by have := O.add_le_add _ _ _ _ hK1 hK1; rw [K.zero_add] at this; exact this
  have hχb : ∀ yy, O.le (K.neg (K.mul (K.add K1 K1) (K.add K1 K1))) (χh yy) ∧ O.le (χh yy) (K.mul (K.add K1 K1) (K.add K1 K1)) :=
    fun yy => bnd_mul K O _ _ _ _ hK2 hK2 (hFpb yy) (hFqb yy)
  have he2 : O.le K.zero (K.add (K.add ε ε) (K.mul ε ε)) := by
    have a := O.add_le_add _ _ _ _ he he; rw [K.zero_add] at a
    have b := O.add_le_add _ _ _ _ a (O.mul_nonneg _ _ he he); rw [K.zero_add] at b; exact b
  -- vanishing of small polymers
  have hvan : ∀ A : List Bool, A.length = P.length → clS (fun r => touch r (zadd p q)) P A = A → cnt A < Rr →
      aW K (pairs els) L fh χh A = K.zero := by
    intro A hA _ hsm
    refine vanish_join K O h1 h10 els hels L P hP p q hpL hqL hpq fh Fp Fq hfd' hFp hFq hfs hFpa A hA (fun i hi hcl => ?_)
    cases e : touch (nthL P i) q with
    | false => rfl
    | true =>
      exfalso
      let σp : List Nat → Bool := fun r => touch r p
      have hb : nthB (ball σp P Rr) i = false := by
        cases eb : nthB (ball σp P Rr) i
        · rfl
        · rw [hfar i hi eb] at e; exact absurd e Bool.noConfusion
      have hcl_len : (clS σp P A).length = P.length := cl_len (Vs σp P) P.length (hV σp P) A hA
      have hR := reach σp P (clS σp P A) hcl_len (cl_idem (Vs σp P) P.length (hV σp P) A hA) Rr i hcl hb
      have hle := leB_cnt _ _ (cl_le (Vs σp P) P.length (hV σp P) A hA)
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hsm (Nat.le_trans hR hle))
  -- area_G in the duplicated system
  have ag := area_G K O h1 h10 (pairs els) (len_pairs els hels) L P (zadd p q) fh χh (K.mul c0 c0) (K.mul m m) (K.mul κ κ)
    (K.add (K.add ε ε) (K.mul ε ε)) (K.mul (K.add K1 K1) (K.add K1 K1)) u x y Dg Rr hP hnL hχd hfd'
    (O.mul_nonneg _ _ hc0 hc0) (by have := Gap.mul_le_mul4 K O _ _ _ _ hc0 hc0 h1 hc1 hc1; rw [K.one_mul] at this; exact this)
    (O.mul_nonneg _ _ hm hm) (by have := Gap.mul_le_mul4 K O _ _ _ _ hm hm h1 hm1 hm1; rw [K.one_mul] at this; exact this)
    (GPerm.one_le_mul K O _ _ hκ1 hκ1 h1) hκm' hwh hwh1 he2 hfh
    (O.mul_nonneg _ _ hK2 hK2) hχb hu0 hu1 hx hy hdeg hsmall hxy hvan M hM
  -- translate
  have eZ0 : Z0 K (pairs els) L fh (K.mul c0 c0) M = K.mul (Zx K els L w M (fun _ => K.one)) (Zx K els L w M (fun _ => K.one)) := by
    show sumK K (fun yy => prodW K (fun i yy => K.add (K.mul c0 c0) (fh i yy)) 0 M yy) _ = _
    rw [sumK_ext K _ _ (fun yy => prodW_congr K _ _ whd yy 0 M)]
    exact Zdup0 K els L w M
  have eZW : ZW K (pairs els) L fh χh (K.mul c0 c0) M = K.add D D := by
    show sumK K (fun yy => K.mul (χh yy) (prodW K (fun i yy => K.add (K.mul c0 c0) (fh i yy)) 0 M yy)) _ = _
    rw [sumK_ext K _ _ (fun yy => by rw [prodW_congr K _ _ whd yy 0 M])]
    exact ZdupW K els L w M Up Uq
  have ag' := ag
  simp only at ag'
  rw [eZ0, eZW] at ag'
  exact ag'

end GapG

#print axioms GapG.gap_G
