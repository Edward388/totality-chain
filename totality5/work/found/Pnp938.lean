/-
  T330 piece 938. found/Pnp938 -- the bit state of the stack machine as one string (route (a)-3,
  CVP in P_RM, step 5: the input bits and the four strings of Pnp932 packed with enc; the five
  parts are read back and packed again by computed maps).

  encZ xl t packs the input bits xl and the state t; ZP holds of packed strings. The projections
  gX, gH, gC, gK, gV return the five parts (gX_val, ..., gV_val) and are computed on ZP (cf_gX, ...,
  cf_gV); packing five computed parts is computed (cf_pack).
    * encZ, ZP, gX, gH, gC, gK, gV, s1, s2, s3, s4; gX_val, gH_val, gC_val, gK_val, gV_val, zp_e0, zp_e1, zp_e2,
      zp_e3, zp_e4, cf_s1, cf_s2, cf_s3, cf_s4, cf_gX, cf_gH, cf_gC, cf_gK,
      cf_gV, cf_pack.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp932
import found.Pnp935

namespace Found.Pnp938

open Found.Pnp4 (enc)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_comp cf_mono)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_cons2)
open Found.Pnp932 (T4)

def encZ (xl : List Bool) (t : T4) : List Bool :=
  enc xl (enc t.1 (enc t.2.1 (enc t.2.2.1 (enc t.2.2.2 []))))

def ZP (z : List Bool) : Prop := Exists fun xl => Exists fun t => z = encZ xl t

def gX (z : List Bool) : List Bool := fE z
def gH (z : List Bool) : List Bool := fE (sE z)
def gC (z : List Bool) : List Bool := fE (sE (sE z))
def gK (z : List Bool) : List Bool := fE (sE (sE (sE z)))
def gV (z : List Bool) : List Bool := fE (sE (sE (sE (sE z))))

theorem gX_val (xl : List Bool) (t : T4) : gX (encZ xl t) = xl := fE_enc _ _
theorem gH_val (xl : List Bool) (t : T4) : gH (encZ xl t) = t.1 := by
  show fE (sE (encZ xl t)) = _
  rw [encZ, sE_enc, fE_enc]
theorem gC_val (xl : List Bool) (t : T4) : gC (encZ xl t) = t.2.1 := by
  show fE (sE (sE (encZ xl t))) = _
  rw [encZ, sE_enc, sE_enc, fE_enc]
theorem gK_val (xl : List Bool) (t : T4) : gK (encZ xl t) = t.2.2.1 := by
  show fE (sE (sE (sE (encZ xl t)))) = _
  rw [encZ, sE_enc, sE_enc, sE_enc, fE_enc]
theorem gV_val (xl : List Bool) (t : T4) : gV (encZ xl t) = t.2.2.2 := by
  show fE (sE (sE (sE (sE (encZ xl t))))) = _
  rw [encZ, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]

/-- The tails after one to four fields. -/
def s1 (z : List Bool) : List Bool := sE z
def s2 (z : List Bool) : List Bool := sE (sE z)
def s3 (z : List Bool) : List Bool := sE (sE (sE z))
def s4 (z : List Bool) : List Bool := sE (sE (sE (sE z)))

theorem zp_e0 (z : List Bool) (h : ZP z) : IsE z := by
  obtain ⟨xl, t, e⟩ := h
  exact ⟨xl, _, e⟩
theorem zp_e1 (z : List Bool) (h : ZP z) : IsE (s1 z) := by
  obtain ⟨xl, t, e⟩ := h
  rw [e]; show IsE (sE (encZ xl t)); rw [encZ, sE_enc]; exact ⟨_, _, rfl⟩
theorem zp_e2 (z : List Bool) (h : ZP z) : IsE (s2 z) := by
  obtain ⟨xl, t, e⟩ := h
  rw [e]; show IsE (sE (sE (encZ xl t))); rw [encZ, sE_enc, sE_enc]; exact ⟨_, _, rfl⟩
theorem zp_e3 (z : List Bool) (h : ZP z) : IsE (s3 z) := by
  obtain ⟨xl, t, e⟩ := h
  rw [e]; show IsE (sE (sE (sE (encZ xl t)))); rw [encZ, sE_enc, sE_enc, sE_enc]; exact ⟨_, _, rfl⟩
theorem zp_e4 (z : List Bool) (h : ZP z) : IsE (s4 z) := by
  obtain ⟨xl, t, e⟩ := h
  rw [e]; show IsE (sE (sE (sE (sE (encZ xl t))))); rw [encZ, sE_enc, sE_enc, sE_enc, sE_enc]; exact ⟨_, _, rfl⟩

theorem cf_s1 : CompF ZP s1 := cf_mono IsE ZP sE cf_drop zp_e0
theorem cf_s2 : CompF ZP s2 := cf_comp ZP IsE s1 sE cf_s1 cf_drop zp_e1
theorem cf_s3 : CompF ZP s3 := cf_comp ZP IsE s2 sE cf_s2 cf_drop zp_e2
theorem cf_s4 : CompF ZP s4 := cf_comp ZP IsE s3 sE cf_s3 cf_drop zp_e3

theorem cf_gX : CompF ZP gX := cf_mono IsE ZP fE cf_fst zp_e0
theorem cf_gH : CompF ZP gH := cf_comp ZP IsE s1 fE cf_s1 cf_fst zp_e1
theorem cf_gC : CompF ZP gC := cf_comp ZP IsE s2 fE cf_s2 cf_fst zp_e2
theorem cf_gK : CompF ZP gK := cf_comp ZP IsE s3 fE cf_s3 cf_fst zp_e3
theorem cf_gV : CompF ZP gV := cf_comp ZP IsE s4 fE cf_s4 cf_fst zp_e4

theorem cf_pack (P : List Bool -> Prop) (a b c d e : List Bool -> List Bool) (ca : CompF P a) (cb : CompF P b)
    (cc : CompF P c) (cd : CompF P d) (ce : CompF P e) :
    CompF P (fun z => encZ (a z) (b z, c z, d z, e z)) :=
  cf_cons2 P _ _ ca (cf_cons2 P _ _ cb (cf_cons2 P _ _ cc (cf_cons2 P _ _ cd (cf_cons2 P _ _ ce (cf_nil P)))))

end Found.Pnp938

#print axioms Found.Pnp938.gX_val
#print axioms Found.Pnp938.gH_val
#print axioms Found.Pnp938.gC_val
#print axioms Found.Pnp938.gK_val
#print axioms Found.Pnp938.gV_val
#print axioms Found.Pnp938.zp_e0
#print axioms Found.Pnp938.zp_e1
#print axioms Found.Pnp938.zp_e2
#print axioms Found.Pnp938.zp_e3
#print axioms Found.Pnp938.zp_e4
#print axioms Found.Pnp938.cf_s1
#print axioms Found.Pnp938.cf_s2
#print axioms Found.Pnp938.cf_s3
#print axioms Found.Pnp938.cf_s4
#print axioms Found.Pnp938.cf_gX
#print axioms Found.Pnp938.cf_gH
#print axioms Found.Pnp938.cf_gC
#print axioms Found.Pnp938.cf_gK
#print axioms Found.Pnp938.cf_gV
#print axioms Found.Pnp938.cf_pack
