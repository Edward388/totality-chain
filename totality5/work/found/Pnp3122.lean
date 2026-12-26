/-
  T330 piece 3122. found/Pnp3122 -- H67 route (i), MagU piece MU3c-28b-3: one word's honest HitL string by one program.
  The honest string hQ of Pnp3119 is hIn with five parts that do not depend on the word z (tr (l L), tr l, the pair
  part, the bit list D, tr m) and the split of z at K = m (l L + 1). A map element enc c (enc z []) with context
  c = ctx a1 a2 a3 a4 a5 (tr K) carries all of them; hW reads the parts by projections (Pnp261 fET, Pnp2181 sET), cuts
  z with the unary take and drop programs of Owf391 and puts the string together with Owf274 cf_cons2, so hW is one
  program on inputs of this shape (cf_hW). Its value is hIn's layout with List.take K z and List.drop K z (hW_val),
  so at the context of Pnp3119 it is hQ (hW_hQ).
    * ctx, Ctx, s1..s5, pj1..pj6, pz and their values and programs, hW, tk_take, dp_drop, hW_val, cf_hW, ctxQ, hW_hQ.
  CIC dependence: none.
-/
import found.Pnp3119
import found.Owf391
namespace Found.Pnp3122
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr tr_len)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Owf37 (tk dp)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)

/-- the context of a word: five fixed parts and the split point in unary. -/
def ctx (a1 a2 a3 a4 a5 kU : List Bool) : List Bool := enc a1 (enc a2 (enc a3 (enc a4 (enc a5 (enc kU [])))))

/-- map elements whose context has this shape with a unary split point. -/
def Ctx (e : List Bool) : Prop :=
  Exists fun a1 => Exists fun a2 => Exists fun a3 => Exists fun a4 => Exists fun a5 => Exists fun K : Nat =>
    Exists fun z : List Bool => e = enc (ctx a1 a2 a3 a4 a5 (tr K)) (enc z [])

def s1 (e : List Bool) : List Bool := sET (fET e)
def s2 (e : List Bool) : List Bool := sET (s1 e)
def s3 (e : List Bool) : List Bool := sET (s2 e)
def s4 (e : List Bool) : List Bool := sET (s3 e)
def s5 (e : List Bool) : List Bool := sET (s4 e)
def pj1 (e : List Bool) : List Bool := fET (fET e)
def pj2 (e : List Bool) : List Bool := fET (s1 e)
def pj3 (e : List Bool) : List Bool := fET (s2 e)
def pj4 (e : List Bool) : List Bool := fET (s3 e)
def pj5 (e : List Bool) : List Bool := fET (s4 e)
def pj6 (e : List Bool) : List Bool := fET (s5 e)
def pz (e : List Bool) : List Bool := fET (sET e)

/-- **the honest string of one word.** -/
def hW (e : List Bool) : List Bool :=
  enc (pj1 e) (enc (pj2 e) (enc (pj3 e) (enc (pj4 e) (enc (pj5 e)
    (enc (tk (pj6 e).length (pz e)) (enc (dp (pj6 e).length (pz e)) []))))))

theorem tk_take : forall (k : Nat) (z : List Bool), tk k z = List.take k z
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, b :: l => congrArg (List.cons b) (tk_take k l)

theorem dp_drop : forall (k : Nat) (z : List Bool), dp k z = List.drop k z
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: l => dp_drop k l

section
variable (a1 a2 a3 a4 a5 kU z : List Bool)
theorem s1_val : s1 (enc (ctx a1 a2 a3 a4 a5 kU) (enc z [])) = enc a2 (enc a3 (enc a4 (enc a5 (enc kU [])))) := by
  unfold s1 ctx
  rw [fET_enc, sET_enc]
theorem s2_val : s2 (enc (ctx a1 a2 a3 a4 a5 kU) (enc z [])) = enc a3 (enc a4 (enc a5 (enc kU []))) := by
  unfold s2
  rw [s1_val, sET_enc]
theorem s3_val : s3 (enc (ctx a1 a2 a3 a4 a5 kU) (enc z [])) = enc a4 (enc a5 (enc kU [])) := by
  unfold s3
  rw [s2_val, sET_enc]
theorem s4_val : s4 (enc (ctx a1 a2 a3 a4 a5 kU) (enc z [])) = enc a5 (enc kU []) := by
  unfold s4
  rw [s3_val, sET_enc]
theorem s5_val : s5 (enc (ctx a1 a2 a3 a4 a5 kU) (enc z [])) = enc kU [] := by
  unfold s5
  rw [s4_val, sET_enc]
theorem pj1_val : pj1 (enc (ctx a1 a2 a3 a4 a5 kU) (enc z [])) = a1 := by
  unfold pj1 ctx
  rw [fET_enc, fET_enc]
theorem pj2_val : pj2 (enc (ctx a1 a2 a3 a4 a5 kU) (enc z [])) = a2 := by
  unfold pj2
  rw [s1_val, fET_enc]
theorem pj3_val : pj3 (enc (ctx a1 a2 a3 a4 a5 kU) (enc z [])) = a3 := by
  unfold pj3
  rw [s2_val, fET_enc]
theorem pj4_val : pj4 (enc (ctx a1 a2 a3 a4 a5 kU) (enc z [])) = a4 := by
  unfold pj4
  rw [s3_val, fET_enc]
theorem pj5_val : pj5 (enc (ctx a1 a2 a3 a4 a5 kU) (enc z [])) = a5 := by
  unfold pj5
  rw [s4_val, fET_enc]
theorem pj6_val : pj6 (enc (ctx a1 a2 a3 a4 a5 kU) (enc z [])) = kU := by
  unfold pj6
  rw [s5_val, fET_enc]
theorem pz_val : pz (enc (ctx a1 a2 a3 a4 a5 kU) (enc z [])) = z := by
  unfold pz
  rw [sET_enc, fET_enc]
end

theorem hW_val (a1 a2 a3 a4 a5 : List Bool) (K : Nat) (z : List Bool) :
    hW (enc (ctx a1 a2 a3 a4 a5 (tr K)) (enc z [])) =
      enc a1 (enc a2 (enc a3 (enc a4 (enc a5 (enc (List.take K z) (enc (List.drop K z) [])))))) := by
  unfold hW
  rw [pj1_val, pj2_val, pj3_val, pj4_val, pj5_val, pj6_val, pz_val, tr_len, tk_take, dp_drop]

theorem cfT (h : List Bool -> List Bool) (c : CompF (fun _ => True) h) : CompF Ctx h :=
  cf_mono (fun _ => True) Ctx h c (fun _ _ => True.intro)

theorem cf_f : CompF Ctx fET := cfT fET cf_fET
theorem cf_s : CompF Ctx sET := cfT sET cf_sET

theorem cf_c (h1 h2 : List Bool -> List Bool) (c1 : CompF (fun _ => True) h1) (c2 : CompF (fun _ => True) h2) :
    CompF (fun _ => True) (fun z => h2 (h1 z)) :=
  cf_comp (fun _ => True) (fun _ => True) h1 h2 c1 c2 (fun _ _ => True.intro)

theorem cf_s1 : CompF (fun _ => True) s1 := cf_c fET sET cf_fET cf_sET
theorem cf_s2 : CompF (fun _ => True) s2 := cf_c s1 sET cf_s1 cf_sET
theorem cf_s3 : CompF (fun _ => True) s3 := cf_c s2 sET cf_s2 cf_sET
theorem cf_s4 : CompF (fun _ => True) s4 := cf_c s3 sET cf_s3 cf_sET
theorem cf_s5 : CompF (fun _ => True) s5 := cf_c s4 sET cf_s4 cf_sET
theorem cf_pj1 : CompF (fun _ => True) pj1 := cf_c fET fET cf_fET cf_fET
theorem cf_pj2 : CompF (fun _ => True) pj2 := cf_c s1 fET cf_s1 cf_fET
theorem cf_pj3 : CompF (fun _ => True) pj3 := cf_c s2 fET cf_s2 cf_fET
theorem cf_pj4 : CompF (fun _ => True) pj4 := cf_c s3 fET cf_s3 cf_fET
theorem cf_pj5 : CompF (fun _ => True) pj5 := cf_c s4 fET cf_s4 cf_fET
theorem cf_pj6 : CompF (fun _ => True) pj6 := cf_c s5 fET cf_s5 cf_fET
theorem cf_pz : CompF (fun _ => True) pz := cf_c sET fET cf_sET cf_fET

theorem pj6_tr (e : List Bool) (he : Ctx e) : Exists fun j => pj6 e = tr j :=
  match he with
  | ⟨a1, a2, a3, a4, a5, K, z, eq⟩ => ⟨K, by
      rw [eq, pj6_val]⟩

/-- **hW is one program on map elements with a context.** -/
theorem cf_hW : CompF Ctx hW := by
  have c1 : CompF Ctx pj1 := cfT pj1 cf_pj1
  have c2 : CompF Ctx pj2 := cfT pj2 cf_pj2
  have c3 : CompF Ctx pj3 := cfT pj3 cf_pj3
  have c4 : CompF Ctx pj4 := cfT pj4 cf_pj4
  have c5 : CompF Ctx pj5 := cfT pj5 cf_pj5
  have ct : CompF Ctx (fun e => tk (pj6 e).length (pz e)) :=
    Found.Owf391.cf_tkU Ctx pj6 pz (cfT pj6 cf_pj6) (cfT pz cf_pz) pj6_tr
  have cd : CompF Ctx (fun e => dp (pj6 e).length (pz e)) :=
    Found.Owf391.cf_dpU Ctx pj6 pz (cfT pj6 cf_pj6) (cfT pz cf_pz) pj6_tr
  have cn : CompF Ctx (fun _ => ([] : List Bool)) := Found.Owf222.cf_nil Ctx
  exact cf_cons2 Ctx _ _ c1 (cf_cons2 Ctx _ _ c2 (cf_cons2 Ctx _ _ c3 (cf_cons2 Ctx _ _ c4 (cf_cons2 Ctx _ _ c5
    (cf_cons2 Ctx _ _ ct (cf_cons2 Ctx _ _ cd cn))))))

/-- the context of the honest strings of Pnp3119. -/
def ctxQ (n L l m : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) : List Bool :=
  ctx (tr (l * L)) (tr l)
    (enc (tr (n + 1)) (enc (tr L) (enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length)
      (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2]))))))
    (false :: Found.Pnp2654.zs (l * L)) (tr m) (tr (m * (l * L + 1)))

/-- **at the context of Pnp3119, hW is the honest string hQ.** -/
theorem hW_hQ (n L l m : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) (z : List Bool) :
    hW (enc (ctxQ n L l m f q) (enc z [])) = Found.Pnp3119.hQ n L l m f q z := by
  unfold ctxQ
  rw [hW_val]
  rfl

end Found.Pnp3122

#print axioms Found.Pnp3122.tk_take
#print axioms Found.Pnp3122.dp_drop
#print axioms Found.Pnp3122.s1_val
#print axioms Found.Pnp3122.s2_val
#print axioms Found.Pnp3122.s3_val
#print axioms Found.Pnp3122.s4_val
#print axioms Found.Pnp3122.s5_val
#print axioms Found.Pnp3122.pj1_val
#print axioms Found.Pnp3122.pj2_val
#print axioms Found.Pnp3122.pj3_val
#print axioms Found.Pnp3122.pj4_val
#print axioms Found.Pnp3122.pj5_val
#print axioms Found.Pnp3122.pj6_val
#print axioms Found.Pnp3122.pz_val
#print axioms Found.Pnp3122.hW_val
#print axioms Found.Pnp3122.cfT
#print axioms Found.Pnp3122.cf_f
#print axioms Found.Pnp3122.cf_s
#print axioms Found.Pnp3122.cf_c
#print axioms Found.Pnp3122.cf_s1
#print axioms Found.Pnp3122.cf_s2
#print axioms Found.Pnp3122.cf_s3
#print axioms Found.Pnp3122.cf_s4
#print axioms Found.Pnp3122.cf_s5
#print axioms Found.Pnp3122.cf_pj1
#print axioms Found.Pnp3122.cf_pj2
#print axioms Found.Pnp3122.cf_pj3
#print axioms Found.Pnp3122.cf_pj4
#print axioms Found.Pnp3122.cf_pj5
#print axioms Found.Pnp3122.cf_pj6
#print axioms Found.Pnp3122.cf_pz
#print axioms Found.Pnp3122.pj6_tr
#print axioms Found.Pnp3122.cf_hW
#print axioms Found.Pnp3122.hW_hQ
