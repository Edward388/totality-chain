/-
  T330 piece 2452. found/Pnp2452 -- the Sigma_3 collapse (M8, collapse step 5).

  For a polynomial-time phi let sig3 y say: some a of length |y| such that every b of length |y| has some c of length
  |y| with phi (enc y (enc a (enc b c))) (ex1, fa2, sig3: searches over allBits). The three NP_RM languages
  L1 = srch V1 k1 (the inner search), L2 = srch V2 k2 (some b makes the code d false on (y, a, b)) and
  L3 = srch V3 k3 (some a makes the code d false on (y, a)) of Pnp2451 form one NP_RM language Lall (np_all).
  collapse: if Lall is in InAccD then sig3 is in InAccD. For each length n take the formula C of L1 on the length of
  enc y (enc a b); the formula D of L2 on enc (encA C []) (enc y a) with that prefix fixed (D' computes "not fa2");
  the formula E of L3 on enc (encA D' []) y with that prefix fixed computes sig3. The code length stays below a fixed
  polynomial (composition of the three bounds), the depth below d3 + 1, the moduli below M3.
  s5_of_sig3: if sig3 is not in InAccD, then S5 (some NP_RM language is not in InAccD), with no case split.
    * bool_eq, anyB_cong, bnn, nz_b2u, enc_pre, subst_ev, ex1, fa2, sig3, L1, L2, L3, Lall, np_all, L1_val, L2_val,
      L3_val, encl, mono2, collapse, s5_of_sig3.
  CIC dependence: none.
-/
import found.Pnp2451

namespace Found.Pnp2452

set_option autoImplicit false

open Found.Pnp3 (PE pe pe_mono pe_comp comp)
open Found.Pnp4 (enc)
open Found.Pnp815 (AF evA dpA)
open Found.Pnp821 (encA)
open Found.Pnp191 (asg)
open Found.Pnp2329 (InAccD)
open Found.Pnp267 (T)
open Found.Pnp1010 (BF)
open Found.Pnp261 (fET fET_enc)
open Found.Pnp266 (wR wR_enc)
open Found.Pnp2444 (b2u)
open Found.Pnp2447 (evO evO_val)
open Found.Pnp2448 (sgP oa_sgP len_sub dp_sgP mod_sgP ev_sgP)
open Found.Pnp2449 (srch tagU acc_tag1 acc_tag2 acc_tag3)
open Found.Pnp2451 (V1 V2 V3 k1 k2 k3 nz chk_len v1_val v2_val v3_val)
open LibAccCompose (substA)
open LibAccRestrict (anyB allBits anyB_all)

theorem bool_eq : forall (a b : Bool), (a = true <-> b = true) -> a = b
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => (h.1 rfl).symm
  | false, true, h => h.2 rfl

theorem anyB_cong (P Q : List Bool -> Bool) (n : Nat) (h : forall c : List Bool, c.length = n -> P c = Q c) :
    anyB P (allBits n) = anyB Q (allBits n) := by
  refine bool_eq _ _ ⟨fun hp => ?_, fun hq => ?_⟩
  · have ⟨c, hc, hpc⟩ := (anyB_all P n).1 hp
    refine (anyB_all Q n).2 ⟨c, hc, ?_⟩
    rw [<- h c hc]
    exact hpc
  · have ⟨c, hc, hqc⟩ := (anyB_all Q n).1 hq
    refine (anyB_all P n).2 ⟨c, hc, ?_⟩
    rw [h c hc]
    exact hqc

theorem bnn : forall b : Bool, (!!b) = b
  | true => rfl
  | false => rfl

theorem nz_b2u : forall v : Bool, nz (b2u v) = !v
  | true => rfl
  | false => rfl

theorem enc_pre (d r : List Bool) : enc d r = enc d [] ++ r := by
  show Found.Pnp4.dbl d ++ (true :: true :: r) = (Found.Pnp4.dbl d ++ [true, true]) ++ r
  rw [Found.Pnp2436.bassoc]
  rfl

theorem subst_ev (p : List Bool) (f : AF) (x : List Bool) :
    evA (asg x) (substA (sgP p) f) = evA (asg (p ++ x)) f := by
  rw [LibAccCompose.ev_sub]
  exact LibAccCompose.ev_congr _ _ (fun i => ev_sgP x p i) f

section
variable (phi : List Bool -> Bool)

def ex1 (y a b : List Bool) : Bool := anyB (fun c => phi (enc y (enc a (enc b c)))) (allBits y.length)
def fa2 (y a : List Bool) : Bool := !anyB (fun b => !ex1 phi y a b) (allBits y.length)
def sig3 (y : List Bool) : Bool := anyB (fun a => fa2 phi y a) (allBits y.length)

def L1 : List Bool -> Bool := srch (V1 phi) k1
def L2 : List Bool -> Bool := srch V2 k2
def L3 : List Bool -> Bool := srch V3 k3
def Lall : List Bool -> Bool := tagU (L1 phi) L2 L3

theorem np_all (hphi : BF T phi) : Found.Owf4.InNPrm (Lall phi) :=
  Found.Pnp2450.np_tag (V1 phi) V2 V3 k1 k2 k3 (Found.Pnp2451.cf_V1 phi hphi) Found.Pnp2451.cf_V2
    Found.Pnp2451.cf_V3 (fun x w h => chk_len _ _ x w h) (fun x w h => chk_len _ _ x w h)
    (fun x w h => chk_len _ _ x w h)

theorem L1_val (y a b : List Bool) : L1 phi (enc y (enc a b)) = ex1 phi y a b := by
  show anyB _ (allBits (k1 (enc y (enc a b)))) = _
  have hk : k1 (enc y (enc a b)) = y.length := by
    unfold k1
    rw [fET_enc]
  rw [hk]
  exact anyB_cong _ _ _ (fun c hc => v1_val phi y a b c hc)

theorem L2_val (C : AF) (y a : List Bool)
    (hC : forall b : List Bool, b.length = y.length -> evA (asg (enc y (enc a b))) C = ex1 phi y a b) :
    L2 (enc (encA C []) (enc y a)) = !fa2 phi y a := by
  show anyB _ (allBits (k2 (enc (encA C []) (enc y a)))) = _
  have hk : k2 (enc (encA C []) (enc y a)) = y.length := by
    unfold k2
    rw [wR_enc, fET_enc]
  rw [hk]
  unfold fa2
  rw [bnn]
  refine anyB_cong _ _ _ (fun b hb => ?_)
  rw [v2_val _ y a b hb, evO_val, nz_b2u, hC b hb]

theorem L3_val (D : AF) (y : List Bool)
    (hD : forall a : List Bool, a.length = y.length -> evA (asg (enc y a)) D = !fa2 phi y a) :
    L3 (enc (encA D []) y) = sig3 phi y := by
  show anyB _ (allBits (k3 (enc (encA D []) y))) = _
  have hk : k3 (enc (encA D []) y) = y.length := by
    unfold k3
    rw [wR_enc]
  rw [hk]
  refine anyB_cong _ _ _ (fun a ha => ?_)
  rw [v3_val _ y a ha, evO_val, nz_b2u, hD a ha, bnn]

theorem encl (d : List Bool) : (enc d []).length = d.length + d.length + 2 + 0 := Found.Owf140.enc_len d []

theorem mono2 (a b k : Nat) (h : a <= b) : a + a + 2 + 0 + k <= b + b + 2 + 0 + k :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add h h) 2) 0) k

theorem len_pre (d x : List Bool) : (enc d x).length = (enc d []).length + x.length := by
  rw [enc_pre d x, Found.Pnp2398.len_appG]

theorem collapse (h : InAccD (Lall phi)) : InAccD (sig3 phi) := by
  have ⟨e1, _, _, f1⟩ := acc_tag1 _ _ _ h
  have ⟨e2, _, _, f2⟩ := acc_tag2 _ _ _ h
  have ⟨e3, d3, M3, f3⟩ := acc_tag3 _ _ _ h
  let Q0 : PE := .add (.add (.add .x .x) (.c 2)) .x
  let Q1 : PE := .add (.add (.add .x .x) (.c 2)) Q0
  let P1 : PE := comp e1 Q1
  let Q2 : PE := .add (.add (.add (.add P1 P1) (.c 2)) (.c 0)) Q0
  let P2 : PE := comp e2 Q2
  let R2 : PE := .add P2 P2
  let Q3 : PE := .add (.add (.add (.add R2 R2) (.c 2)) (.c 0)) .x
  let P3 : PE := comp e3 Q3
  refine ⟨.add P3 P3, d3 + 1, M3, fun n => ?_⟩
  -- level 1
  have ⟨C, hCl, _, _, hCv⟩ := f1 (pe Q1 n)
  have hC : forall y a b : List Bool, y.length = n -> a.length = n -> b.length = y.length ->
      evA (asg (enc y (enc a b))) C = ex1 phi y a b := by
    intro y a b hy ha hb
    rw [hCv _ (by rw [Found.Owf140.enc_len, Found.Owf140.enc_len, hb, hy, ha]; rfl), L1_val]
  have hdC : (encA C []).length <= pe P1 n := by
    show _ <= pe (comp e1 Q1) n
    rw [pe_comp]
    exact hCl
  -- level 2
  let N2 : Nat := (enc (encA C []) []).length + pe Q0 n
  have ⟨D, hDl, _, _, hDv⟩ := f2 N2
  let D' : AF := substA (sgP (enc (encA C []) [])) D
  have hD : forall y a : List Bool, y.length = n -> a.length = y.length -> evA (asg (enc y a)) D' = !fa2 phi y a := by
    intro y a hy ha
    show evA (asg (enc y a)) (substA (sgP (enc (encA C []) [])) D) = _
    rw [subst_ev, <- enc_pre]
    rw [hDv _ (by rw [len_pre, Found.Owf140.enc_len y a, ha, hy]; rfl)]
    exact L2_val phi C y a (fun b hb => hC y a b hy (ha.trans hy) hb)
  have hN2 : N2 <= pe Q2 n := by
    show (enc (encA C []) []).length + pe Q0 n <= pe P1 n + pe P1 n + 2 + 0 + pe Q0 n
    rw [encl]
    exact mono2 _ _ _ hdC
  have hDb : (encA D []).length <= pe P2 n := by
    show _ <= pe (comp e2 Q2) n
    rw [pe_comp]
    exact Nat.le_trans hDl (pe_mono _ _ hN2 e2)
  have hdD : (encA D' []).length <= pe R2 n :=
    Nat.le_trans (Nat.le_succ _) (Nat.le_trans (len_sub _ (fun i => oa_sgP _ i) D) (Nat.add_le_add hDb hDb))
  -- level 3
  let N3 : Nat := (enc (encA D' []) []).length + n
  have ⟨E, hEl, hEd, hEm, hEv⟩ := f3 N3
  have hN3 : N3 <= pe Q3 n := by
    show (enc (encA D' []) []).length + n <= pe R2 n + pe R2 n + 2 + 0 + n
    rw [encl]
    exact mono2 _ _ _ hdD
  have hEb : (encA E []).length <= pe P3 n := by
    show _ <= pe (comp e3 Q3) n
    rw [pe_comp]
    exact Nat.le_trans hEl (pe_mono _ _ hN3 e3)
  refine ⟨substA (sgP (enc (encA D' []) [])) E, ?_, ?_, ?_, ?_⟩
  · exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (len_sub _ (fun i => oa_sgP _ i) E) (Nat.add_le_add hEb hEb))
  · exact Nat.le_trans (LibAccCompose.dp_sub _ 1 (dp_sgP _) E) (Nat.add_le_add_right hEd 1)
  · exact Found.Pnp2298.modLe_of M3 _ (LibAccCompose.mod_sub _ M3 (mod_sgP M3 _) E (Found.Pnp2298.modLe_to M3 E hEm))
  · intro y hy
    rw [subst_ev, <- enc_pre, hEv _ (by rw [len_pre, hy])]
    exact L3_val phi D' y (fun a ha => hD y a hy ha)

/-- If sig3 is not in InAccD, some NP_RM language is not in InAccD. -/
theorem s5_of_sig3 (hphi : BF T phi) (h : Not (InAccD (sig3 phi))) : Found.Pnp2329.S5 :=
  ⟨Lall phi, np_all phi hphi, fun hL => h (collapse phi hL)⟩

end

end Found.Pnp2452

#print axioms Found.Pnp2452.bool_eq
#print axioms Found.Pnp2452.anyB_cong
#print axioms Found.Pnp2452.bnn
#print axioms Found.Pnp2452.nz_b2u
#print axioms Found.Pnp2452.enc_pre
#print axioms Found.Pnp2452.subst_ev
#print axioms Found.Pnp2452.np_all
#print axioms Found.Pnp2452.L1_val
#print axioms Found.Pnp2452.L2_val
#print axioms Found.Pnp2452.L3_val
#print axioms Found.Pnp2452.encl
#print axioms Found.Pnp2452.mono2
#print axioms Found.Pnp2452.len_pre
#print axioms Found.Pnp2452.collapse
#print axioms Found.Pnp2452.s5_of_sig3
