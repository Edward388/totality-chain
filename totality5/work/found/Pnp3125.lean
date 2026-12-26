/-
  T330 piece 3125. found/Pnp3125 -- H67 route (i), MagU piece MU3c-28b-4: all honest HitL strings of one seed list by
  one program. wrapW e = enc (hW e) [] (Pnp3122) is one program on context elements (cf_wrapW). The list map of
  Pnp1001 (cf_mapR) applies it to every word of an encoded list under one context, so mapR wrapW [] is one program on
  the inputs RM Ctx CtxOK wrapW Bh (cf_mapW: the context has the ctx shape, outputs of polynomial length). At the
  context ctxQ of Pnp3122 the result is the encoded list of hQs (mapW_hQs, by Pnp1001.mapR_val, Pnp3122.hW_hQ and
  Owf318.enc_app), which is the list Pnp3119.thrQ_ansH counts.
    * CtxOK, wrapW, cf_wrapW, ctx_ok, cat_hQs, cf_mapW, mapW_hQs.
  CIC dependence: none.
-/
import found.Pnp3122
import found.Owf318
namespace Found.Pnp3125
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_mono)
open Found.Owf274 (cf_cons2)
open Found.Pnp1001 (mapR catM RM cf_mapR mapR_val)
open Found.Pnp3122 (ctx Ctx hW cf_hW ctxQ hW_hQ)
open Found.Pnp3119 (hQ hQs)

/-- contexts of the ctx shape with a unary split point. -/
def CtxOK (c : List Bool) : Prop :=
  Exists fun a1 => Exists fun a2 => Exists fun a3 => Exists fun a4 => Exists fun a5 => Exists fun K : Nat =>
    c = ctx a1 a2 a3 a4 a5 (tr K)

/-- one honest string as a list entry. -/
def wrapW (e : List Bool) : List Bool := enc (hW e) []

theorem cf_wrapW : CompF Ctx wrapW :=
  cf_cons2 Ctx hW (fun _ => []) cf_hW (Found.Owf222.cf_nil Ctx)

theorem ctx_ok (c x : List Bool) (h : CtxOK c) : Ctx (enc c (enc x [])) :=
  match h with
  | ⟨a1, a2, a3, a4, a5, K, e⟩ => ⟨a1, a2, a3, a4, a5, K, x, by rw [e]⟩

theorem cat_hQs (n L l m : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) :
    forall ws : List (List Bool),
      catM (fun x => wrapW (enc (ctxQ n L l m f q) (enc x []))) ws = cList (fun x => x) (hQs n L l m f q ws)
  | [] => rfl
  | z :: ws => by
    show wrapW (enc (ctxQ n L l m f q) (enc z [])) ++ catM (fun x => wrapW (enc (ctxQ n L l m f q) (enc x []))) ws =
      enc (hQ n L l m f q z) (cList (fun x => x) (hQs n L l m f q ws))
    rw [cat_hQs n L l m f q ws]
    unfold wrapW
    rw [hW_hQ, Found.Owf318.enc_app]

/-- **the map of wrapW is one program.** -/
theorem cf_mapW (Bh : PE) : CompF (RM Ctx CtxOK wrapW Bh) (mapR wrapW []) :=
  cf_mapR wrapW [] Ctx CtxOK Bh cf_wrapW (Found.Owf222.cf_nil _) (fun c hc => ctx_ok c [] hc)

/-- **its value at the context ctxQ is the encoded list of honest strings.** -/
theorem mapW_hQs (n L l m : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool))
    (ws : List (List Bool)) :
    mapR wrapW [] (enc (ctxQ n L l m f q) (enc (cList (fun x => x) ws) [])) = cList (fun x => x) (hQs n L l m f q ws) :=
  (mapR_val wrapW [] (ctxQ n L l m f q) ws).trans (cat_hQs n L l m f q ws)

end Found.Pnp3125

#print axioms Found.Pnp3125.cf_wrapW
#print axioms Found.Pnp3125.ctx_ok
#print axioms Found.Pnp3125.cat_hQs
#print axioms Found.Pnp3125.cf_mapW
#print axioms Found.Pnp3125.mapW_hQs
