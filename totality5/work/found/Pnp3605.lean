/-
  T330 piece 3605. found/Pnp3605 -- H67 route (i), step 8f-7k (path P6): the seedless approximate counter as one test.
  The Lautemann form of the counter's question is: some shift string ss of the prescribed length R (field 7 of x)
  such that every point g of length lw (field 6 of x) has an offset u whose window, xor-ed with g, makes the question
  HitL true (W0, Pnp3604). Built from W0 with the bounded quantifiers exS (Pnp3603) and allW (Pnp3256) and the bound
  pe .x (the length itself), this is the single test Phi; under NP_RM in P_RM (a theorem hypothesis, never an axiom)
  Phi is a test (bf_Phi), and it uses no seed family. Phi_iff spells out its meaning.
    * A1, B1, C1, D1, Phi, bf_Phi, Phi_iff (with or_r of Pnp1077 and and_t of Pnp1111).
  CIC dependence: none.
-/
import found.Pnp3604
import found.Pnp1077
namespace Found.Pnp3605
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp)
open Found.Pnp1010 (BF)
open Found.Pnp261 (fET cf_fET)
open Found.Pnp266 (wR cf_wR)
open Found.Pnp267 (T)
open Found.Pnp3603 (exS exS_iff)
open Found.Pnp3256 (allW allW_iff)
open Found.Pnp3604 (W0 fld)

/-- some offset u makes the shifted question true (Y = enc (enc x ss) g). -/
def A1 (Y : List Bool) : Bool := exS W0 .x Y

/-- g has the wrong length, or some offset works. -/
def B1 (Y : List Bool) : Bool := !(Nat.beq (wR Y).length (fld 6 (fET (fET Y))).length) || A1 Y

/-- every point g passes (X1 = enc x ss). -/
def C1 (X1 : List Bool) : Bool := allW B1 .x X1

/-- ss has length R and every point passes. -/
def D1 (X1 : List Bool) : Bool := Nat.beq (wR X1).length (fld 7 (fET X1)).length && C1 X1

/-- **the seedless approximate counter.** -/
def Phi (x : List Bool) : Bool := exS D1 .x x

theorem bf_Phi (hp : Found.Pnp3035.NPinP) : BF T Phi := by
  have bA : BF T A1 := Found.Pnp3603.bf_exS hp W0 .x (Found.Pnp3604.bf_W0 hp)
  have cF : CompF T (fun Y => fET (fET Y)) := cf_comp T T fET fET cf_fET cf_fET (fun _ _ => True.intro)
  have bE : BF T (fun Y => Nat.beq (wR Y).length (fld 6 (fET (fET Y))).length) :=
    Found.Pnp1010.bf_beq T _ _ (Found.Pnp1057.cf_len wR cf_wR) (Found.Pnp1057.cf_len _ (Found.Pnp3604.cf_fld 6 _ cF))
  have bB : BF T B1 := Found.Pnp1010.bf_or T _ _ (Found.Pnp1010.bf_not T _ bE) bA
  have bC : BF T C1 := Found.Pnp3256.bf_allW B1 .x hp bB
  have bE2 : BF T (fun X1 => Nat.beq (wR X1).length (fld 7 (fET X1)).length) :=
    Found.Pnp1010.bf_beq T _ _ (Found.Pnp1057.cf_len wR cf_wR) (Found.Pnp1057.cf_len _ (Found.Pnp3604.cf_fld 7 _ cf_fET))
  have bD : BF T D1 := Found.Pnp1010.bf_and T _ _ bE2 bC
  exact Found.Pnp3603.bf_exS hp D1 .x bD

/-- **what Phi says.** -/
theorem Phi_iff (x : List Bool) :
    Phi x = true <-> Exists fun ss : List Bool => ss.length <= x.length /\
      ss.length = (fld 7 x).length /\
      forall g : List Bool, g.length <= (enc x ss).length -> g.length = (fld 6 x).length ->
        Exists fun u : List Bool => u.length <= (enc (enc x ss) g).length /\
          W0 (enc (enc (enc x ss) g) u) = true := by
  constructor
  · intro h
    match (exS_iff D1 .x x).1 h with
    | ⟨ss, hl, hd⟩ =>
      have hd' := Found.Pnp1111.and_t _ _ hd
      have e1 : (wR (enc x ss)).length = (fld 7 (fET (enc x ss))).length := Nat.eq_of_beq_eq_true hd'.1
      rw [Found.Pnp266.wR_enc, Found.Pnp261.fET_enc] at e1
      refine ⟨ss, hl, e1, fun g hg hgl => ?_⟩
      have hb := (allW_iff B1 .x (enc x ss)).1 hd'.2 g hg
      have hb' : A1 (enc (enc x ss) g) = true := by
        refine Found.Pnp1077.or_r _ _ hb ?_
        show Nat.beq (wR (enc (enc x ss) g)).length (fld 6 (fET (fET (enc (enc x ss) g)))).length = true
        rw [Found.Pnp266.wR_enc, Found.Pnp261.fET_enc, Found.Pnp261.fET_enc, hgl]
        exact Found.Pnp2643.beq_self _
      exact (exS_iff W0 .x _).1 hb'
  · intro ⟨ss, hl, he, hall⟩
    refine (exS_iff D1 .x x).2 ⟨ss, hl, ?_⟩
    have h1 : Nat.beq (wR (enc x ss)).length (fld 7 (fET (enc x ss))).length = true := by
      rw [Found.Pnp266.wR_enc, Found.Pnp261.fET_enc, he]
      exact Found.Pnp2643.beq_self _
    have h2 : C1 (enc x ss) = true := by
      refine (allW_iff B1 .x (enc x ss)).2 (fun g hg => ?_)
      show ((!(Nat.beq (wR (enc (enc x ss) g)).length (fld 6 (fET (fET (enc (enc x ss) g)))).length)) ||
        A1 (enc (enc x ss) g)) = true
      rw [Found.Pnp266.wR_enc, Found.Pnp261.fET_enc, Found.Pnp261.fET_enc]
      cases e : Nat.beq g.length (fld 6 x).length with
      | false => rfl
      | true =>
        have hA : A1 (enc (enc x ss) g) = true := (exS_iff W0 .x _).2 (hall g hg (Nat.eq_of_beq_eq_true e))
        rw [hA]; rfl
    show (Nat.beq (wR (enc x ss)).length (fld 7 (fET (enc x ss))).length && C1 (enc x ss)) = true
    rw [h1, h2]; rfl

end Found.Pnp3605

#print axioms Found.Pnp3605.bf_Phi
#print axioms Found.Pnp3605.Phi_iff
