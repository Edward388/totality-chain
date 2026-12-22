/-
  T330 piece 2522. found/Pnp2522 -- the Sigma_3 collapse for P/poly: CollapseP is a theorem (chain 6-7, CollapseP
  step 4).
  The circuit form of Pnp2452.collapse. LallP phi = tagU L1 M2 M3 with the circuit verifiers W2, W3 of Pnp2517 is in
  NP_RM (np_allP). If LallP is in InPpoly, so is sig3 phi (collapseP): take the circuit of L1 at the length of
  enc y (enc a b) and normalize it (Pnp2519.norm, so its description d has polynomial length); fix the prefix d in the
  circuit of M2 (Pnp2521.acc_sub), which then computes not fa2 on enc y a; normalize again and fix that description in
  the circuit of M3, which then computes sig3. The circuit value of Pnp968 reads assignments as rdW, equal to asg
  pointwise (acc_cong, cvp_asg). With the bridge sig3 phi0 = Sig3Lang (Pnp2456) and bf_phi0 (Pnp2463):
  collapse_P : CollapseP (the statement of Pnp2507), and o0_of_iii : H67iii -> H67o, so the chain reads
  Sig3Lang not in InAccD and H67iii imply O0, with no collapse hypothesis left.
    * ppoly_congr, ppoly_tag1, ppoly_tag2, ppoly_tag3, ev_cong, acc_cong, cvp_asg, M2, M3, LallP, np_allP, M2_val,
      M3_val, bnd, bnd_le, collapseP, s7_of_sig3, collapse_P, o0_of_iii, o0_of_sig3_iii.
  CIC dependence: none.
-/
import found.Pnp2463
import found.Pnp2507
import found.Pnp2517
import found.Pnp2521
import lib.Semi

namespace Found.Pnp2522

set_option autoImplicit false

open Found.Pnp3 (PE pe pe_mono pe_comp comp)
open Found.Pnp4 (enc)
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC sizeC InPpoly)
open Found.Pnp760 (encD)
open Found.Pnp191 (asg)
open Found.Pnp1010 (BF)
open Found.Pnp267 (T)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp266 (wR wR_enc)
open Found.Pnp2449 (srch tagU)
open Found.Pnp2451 (k1 k2 k3 V1 chk_len)
open Found.Pnp2452 (ex1 fa2 sig3 L1 L1_val anyB_cong bnn enc_pre len_pre encl mono2 bool_eq)
open Found.Pnp2517 (W2 W3 w2_val w3_val cf_W2 cf_W3)
open Found.Pnp968 (cvpZ cvp_enc)
open Found.Pnp2521 (subF acc_sub size_sub)
open LibAccRestrict (anyB allBits)
open LibAccSig3Bin (Sig3Lang)

theorem ppoly_congr (L L' : List Bool -> Bool) (h : forall x, L x = L' x) (hL : InPpoly L) : InPpoly L' := by
  have ⟨e, hf⟩ := hL
  refine ⟨e, fun n => ?_⟩
  have ⟨C, o, hs, hv⟩ := hf n
  exact ⟨C, o, hs, fun x hx => (hv x hx).trans (h x)⟩

theorem ppoly_tag1 (A B D : List Bool -> Bool) (h : InPpoly (tagU A B D)) : InPpoly A :=
  ppoly_congr _ _ (fun _ => rfl) (Found.Pnp2521.ppoly_prefix _ (fun _ => [false, false]) (.c 2) (fun _ => Nat.le_refl 2) h)
theorem ppoly_tag2 (A B D : List Bool -> Bool) (h : InPpoly (tagU A B D)) : InPpoly B :=
  ppoly_congr _ _ (fun _ => rfl) (Found.Pnp2521.ppoly_prefix _ (fun _ => [false, true]) (.c 2) (fun _ => Nat.le_refl 2) h)
theorem ppoly_tag3 (A B D : List Bool -> Bool) (h : InPpoly (tagU A B D)) : InPpoly D :=
  ppoly_congr _ _ (fun _ => rfl) (Found.Pnp2521.ppoly_prefix _ (fun _ => [true, false]) (.c 2) (fun _ => Nat.le_refl 2) h)

theorem ev_cong {V : Type} (f g : V -> Bool) (h : forall v, f v = g v) : forall F : FmV V, evV f F = evV g F
  | .var v => h v
  | .cst _ => rfl
  | .neg F => by
    show (!evV f F) = !evV g F
    rw [ev_cong f g h F]
  | .and F G => by
    show (evV f F && evV f G) = (evV g F && evV g G)
    rw [ev_cong f g h F, ev_cong f g h G]
  | .or F G => by
    show (evV f F || evV f G) = (evV g F || evV g G)
    rw [ev_cong f g h F, ev_cong f g h G]

theorem acc_cong (a b : Nat -> Bool) (h : forall i, a i = b i) : forall (C : Circ) (vs : List Bool),
    accC a vs C = accC b vs C
  | [], _ => rfl
  | g :: C, vs => by
    show accC a (vs ++ [evV (rdV a vs) g]) C = accC b (vs ++ [evV (rdV b vs) g]) C
    have hv : forall v, rdV a vs v = rdV b vs v := fun v => by
      cases v with
      | inl i => exact h i
      | inr _ => rfl
    rw [ev_cong (rdV a vs) (rdV b vs) hv g]
    exact acc_cong a b h C _

theorem cvp_asg (xl : List Bool) (C : Circ) (o : Nat) : cvpZ (enc xl (encD C o)) = rdW (evalC (asg xl) C) o := by
  rw [cvp_enc]
  exact congrArg (fun l => rdW l o) (acc_cong _ _ (fun i => Found.Pnp2519.rdW_asg xl i) C [])

def M2 : List Bool -> Bool := srch W2 k2
def M3 : List Bool -> Bool := srch W3 k3

section
variable (phi : List Bool -> Bool)

def LallP : List Bool -> Bool := tagU (L1 phi) M2 M3

theorem np_allP (hphi : BF T phi) : Found.Owf4.InNPrm (LallP phi) :=
  Found.Pnp2450.np_tag (V1 phi) W2 W3 k1 k2 k3 (Found.Pnp2451.cf_V1 phi hphi) cf_W2 cf_W3
    (fun x w h => chk_len _ _ x w h) (fun x w h => chk_len _ _ x w h) (fun x w h => chk_len _ _ x w h)

theorem M2_val (C : Circ) (o : Nat) (y a : List Bool)
    (hC : forall b : List Bool, b.length = y.length -> rdW (evalC (asg (enc y (enc a b))) C) o = ex1 phi y a b) :
    M2 (enc (encD C o) (enc y a)) = !fa2 phi y a := by
  show anyB _ (allBits (k2 (enc (encD C o) (enc y a)))) = _
  have hk : k2 (enc (encD C o) (enc y a)) = y.length := by
    unfold k2
    rw [wR_enc, fET_enc]
  rw [hk]
  unfold fa2
  rw [bnn]
  refine anyB_cong _ _ _ (fun b hb => ?_)
  rw [w2_val _ y a b hb, cvp_asg, hC b hb]

theorem M3_val (D : Circ) (o : Nat) (y : List Bool)
    (hD : forall a : List Bool, a.length = y.length -> rdW (evalC (asg (enc y a)) D) o = !fa2 phi y a) :
    M3 (enc (encD D o) y) = sig3 phi y := by
  show anyB _ (allBits (k3 (enc (encD D o) y))) = _
  have hk : k3 (enc (encD D o) y) = y.length := by
    unfold k3
    rw [wR_enc]
  rw [hk]
  refine anyB_cong _ _ _ (fun a ha => ?_)
  rw [w3_val _ y a ha, cvp_asg, hD a ha, bnn]

end

/-- The description bound of Pnp2519.norm as a polynomial expression. -/
def bnd (S N : PE) : PE :=
  .add (.add (.mul (.add S (.c 1)) (.add (.mul (.add (.add S S) (.c 1)) (.add (.add N S) (.c 7))) (.c 1))) S) (.c 2)

theorem bnd_le (s N : Nat) (S Nn : PE) (n : Nat) (hs : s <= pe S n) (hN : N <= pe Nn n) :
    (s + 1) * ((2 * s + 1) * (N + s + 7) + 1) + s + 2 <= pe (bnd S Nn) n := by
  show _ <= (pe S n + 1) * ((pe S n + pe S n + 1) * (pe Nn n + pe S n + 7) + 1) + pe S n + 2
  have e : 2 * s + 1 = s + s + 1 := by lib_nat
  rw [e]
  generalize pe S n = A at hs ⊢
  generalize pe Nn n = B at hN ⊢
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_right hs 1)
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hs hs) 1)
      (Nat.add_le_add_right (Nat.add_le_add hN hs) 7)) 1)) hs) 2

section
variable (phi : List Bool -> Bool)

/-- **The Sigma_3 collapse for P/poly.** -/
theorem collapseP (h : InPpoly (LallP phi)) : InPpoly (sig3 phi) := by
  have ⟨e1, f1⟩ := ppoly_tag1 _ _ _ h
  have ⟨e2, f2⟩ := ppoly_tag2 _ _ _ h
  have ⟨e3, f3⟩ := ppoly_tag3 _ _ _ h
  let Q0 : PE := .add (.add (.add .x .x) (.c 2)) .x
  let Q1 : PE := .add (.add (.add .x .x) (.c 2)) Q0
  let P1 : PE := comp e1 Q1
  let R1 : PE := bnd P1 Q1
  let Q2 : PE := .add (.add (.add (.add R1 R1) (.c 2)) (.c 0)) Q0
  let P2 : PE := comp e2 Q2
  let R2 : PE := bnd P2 Q0
  let Q3 : PE := .add (.add (.add (.add R2 R2) (.c 2)) (.c 0)) .x
  let P3 : PE := comp e3 Q3
  refine ⟨P3, fun n => ?_⟩
  -- level 1
  have ⟨C, o, hCs, hCv⟩ := f1 (pe Q1 n)
  have ⟨C1, o1, _, hC1l, hC1v⟩ := Found.Pnp2519.norm (pe Q1 n) C o
  have hC : forall y a b : List Bool, y.length = n -> a.length = n -> b.length = y.length ->
      rdW (evalC (asg (enc y (enc a b))) C1) o1 = ex1 phi y a b := by
    intro y a b hy ha hb
    have hl : (enc y (enc a b)).length = pe Q1 n := by
      rw [Found.Owf140.enc_len, Found.Owf140.enc_len, hb, hy, ha]; rfl
    rw [hC1v _ hl, hCv _ hl, L1_val]
  have hs1 : sizeC C <= pe P1 n := by
    show _ <= pe (comp e1 Q1) n
    rw [pe_comp]
    exact hCs
  have hdC : (encD C1 o1).length <= pe R1 n :=
    Nat.le_trans hC1l (bnd_le _ _ P1 Q1 n hs1 (Nat.le_refl _))
  -- level 2
  let N2 : Nat := (enc (encD C1 o1) []).length + pe Q0 n
  have ⟨D, oD, hDs, hDv⟩ := f2 N2
  have hD : forall y a : List Bool, y.length = n -> a.length = y.length ->
      rdW (evalC (asg (enc y a)) (D.map (subF (enc (encD C1 o1) [])))) oD = !fa2 phi y a := by
    intro y a hy ha
    show rdW (accC (asg (enc y a)) [] (D.map (subF (enc (encD C1 o1) [])))) oD = _
    rw [acc_sub, ← enc_pre]
    have q := hDv (enc (encD C1 o1) (enc y a)) (by rw [len_pre, Found.Owf140.enc_len y a, ha, hy]; rfl)
    rw [M2_val phi C1 o1 y a (fun b hb => hC y a b hy (ha.trans hy) hb)] at q
    exact q
  have hN2 : N2 <= pe Q2 n := by
    show (enc (encD C1 o1) []).length + pe Q0 n <= pe R1 n + pe R1 n + 2 + 0 + pe Q0 n
    rw [encl]
    exact mono2 _ _ _ hdC
  have hs2 : sizeC (D.map (subF (enc (encD C1 o1) []))) <= pe P2 n := by
    rw [size_sub]
    show _ <= pe (comp e2 Q2) n
    rw [pe_comp]
    exact Nat.le_trans hDs (pe_mono _ _ hN2 e2)
  have ⟨D3, o3, _, hD3l, hD3v⟩ := Found.Pnp2519.norm (pe Q0 n) (D.map (subF (enc (encD C1 o1) []))) oD
  have hdD : (encD D3 o3).length <= pe R2 n :=
    Nat.le_trans hD3l (bnd_le _ _ P2 Q0 n hs2 (Nat.le_refl _))
  have hD3 : forall y a : List Bool, y.length = n -> a.length = y.length ->
      rdW (evalC (asg (enc y a)) D3) o3 = !fa2 phi y a := by
    intro y a hy ha
    have hl : (enc y a).length = pe Q0 n := by
      rw [Found.Owf140.enc_len, ha, hy]; rfl
    rw [hD3v _ hl, hD y a hy ha]
  -- level 3
  let N3 : Nat := (enc (encD D3 o3) []).length + n
  have ⟨E, oE, hEs, hEv⟩ := f3 N3
  have hN3 : N3 <= pe Q3 n := by
    show (enc (encD D3 o3) []).length + n <= pe R2 n + pe R2 n + 2 + 0 + n
    rw [encl]
    exact mono2 _ _ _ hdD
  refine ⟨E.map (subF (enc (encD D3 o3) [])), oE, ?_, ?_⟩
  · rw [size_sub]
    show _ <= pe (comp e3 Q3) n
    rw [pe_comp]
    exact Nat.le_trans hEs (pe_mono _ _ hN3 e3)
  · intro y hy
    show rdW (accC (asg y) [] (E.map (subF (enc (encD D3 o3) [])))) oE = sig3 phi y
    rw [acc_sub, ← enc_pre]
    have q := hEv (enc (encD D3 o3) y) (by rw [len_pre, hy])
    rw [M3_val phi D3 o3 y (fun a ha => hD3 y a hy ha)] at q
    exact q

/-- If sig3 phi is not in P/poly, some NP_RM language is not in P/poly. -/
theorem s7_of_sig3 (hphi : BF T phi) (h : Not (InPpoly (sig3 phi))) : Found.Pnp2329.S7 :=
  ⟨LallP phi, np_allP phi hphi, fun hL => h (collapseP phi hL)⟩

end

/-- **CollapseP (Pnp2507) holds.** -/
theorem collapse_P : Found.Pnp2507.CollapseP := fun _ hL hn =>
  s7_of_sig3 Found.Pnp2456.phi0 Found.Pnp2463.bf_phi0 (fun hP => hn (ppoly_congr _ _
    (fun y => bool_eq _ _ ((Found.Pnp2456.bridge y).trans (hL y).symm)) hP))

/-- **H67iii alone gives H67o.** -/
theorem o0_of_iii (h : Found.Pnp2507.H67iii) : Found.Pnp2505.H67o :=
  Found.Pnp2507.h67iii_o h collapse_P

/-- **Sig3Lang outside InAccD and H67iii give O0.** -/
theorem o0_of_sig3_iii (L : List Bool -> Bool) (hL : forall y, L y = true <-> Sig3Lang y)
    (hn : Not (Found.Pnp2329.InAccD L)) (h : Found.Pnp2507.H67iii) : Found.Pnp2329.O0 :=
  o0_of_iii h L hL hn

end Found.Pnp2522

#print axioms Found.Pnp2522.ppoly_congr
#print axioms Found.Pnp2522.ppoly_tag1
#print axioms Found.Pnp2522.ppoly_tag2
#print axioms Found.Pnp2522.ppoly_tag3
#print axioms Found.Pnp2522.ev_cong
#print axioms Found.Pnp2522.acc_cong
#print axioms Found.Pnp2522.cvp_asg
#print axioms Found.Pnp2522.np_allP
#print axioms Found.Pnp2522.M2_val
#print axioms Found.Pnp2522.M3_val
#print axioms Found.Pnp2522.bnd_le
#print axioms Found.Pnp2522.collapseP
#print axioms Found.Pnp2522.s7_of_sig3
#print axioms Found.Pnp2522.collapse_P
#print axioms Found.Pnp2522.o0_of_iii
#print axioms Found.Pnp2522.o0_of_sig3_iii
