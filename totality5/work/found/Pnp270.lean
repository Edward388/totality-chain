/-
  T330 piece 270. found/Pnp270 -- the binary clause code and the computed literal blocks
  (route W, step W2: the succinct tableau is computed from short indices).

  A literal (s, (t, (c, b))) is coded as enc [s] (enc (binB L t) (enc (binB L c) 1^b)) with the
  time and the cell in L-bit binary; a clause is the concatenation of the coded literals, each
  wrapped as enc _ []. The piece map pcB reads (ctx = enc T (enc C []), 1^i, [q]) on every such
  string and gives the code of the literal (!q, (t, (c, i))). A block wc (readV t c i k) q tl of
  a window clause is then mcat pcB (Pnp269) followed by the code of tl, and wc splits along an
  appended variable list.
    * litE, litP, encCl, encCl_app, negb, negb_val, cf_negb, pcB, pcB_val, cf_pcB;
    * wc_app, block_enc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp269

namespace Found.Pnp270

open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_mono cf_comp)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_one cf_cons2)
open Found.Owf283 (cf_selS)
open Found.Owf308 (lead cf_lead binB)
open Found.Pnp8 (wc)
open Found.Pnp9 (V readV)
open Found.Pnp238 (app_assoc')
open Found.Pnp240 (dp0)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp266 (wR wR_enc cf_wR cf_false)
open Found.Pnp269 (mcat IsPc)

section
variable (L : Nat)

def litE (l : Bool × V) : List Bool := enc [l.1] (enc (binB L l.2.1) (enc (binB L l.2.2.1) (tr l.2.2.2)))
def litP (l : Bool × V) : List Bool := enc (litE L l) []

def encCl : List (Bool × V) -> List Bool
  | [] => []
  | l :: ls => litP L l ++ encCl ls

theorem encCl_app : forall (A B : List (Bool × V)), encCl L (A ++ B) = encCl L A ++ encCl L B
  | [], _ => rfl
  | l :: A, B => by
    show litP L l ++ encCl L (A ++ B) = (litP L l ++ encCl L A) ++ encCl L B
    rw [encCl_app A B, app_assoc']

end

/-- The negation of a one-bit list. -/
def negb (u : List Bool) : List Bool := selE [false] (tr 1) 1 (lead u)

theorem negb_val (b : Bool) : negb [b] = [!b] := by
  cases b with
  | false => exact sel_gt _ _ 1 0 (Nat.lt_succ_self 0)
  | true => exact sel_le _ _ 1 1 (Nat.le_refl 1)

theorem cf_negb (P : List Bool -> Prop) (h : List Bool -> List Bool) (c : CompF P h) :
    CompF P (fun z => negb (h z)) :=
  cf_selS P (fun _ => [false]) (fun _ => tr 1) (fun _ => 1) (fun z => lead (h z)) (cf_false P) (cf_one P) (cf_one P)
    (cf_comp P (fun _ => True) h (fun y => tr (lead y)) c (cf_lead _) (fun _ _ => True.intro))

/-- The literal piece on enc ctx (enc 1^i u), ctx = enc T (enc C []). -/
def pcB (z : List Bool) : List Bool :=
  enc (enc (negb (sE (sE z))) (enc (fET (fE z)) (enc (fET (wR (fE z))) (fE (sE z))))) []

theorem pcB_val (T C : List Bool) (i : Nat) (b : Bool) :
    pcB (enc (enc T (enc C [])) (enc (tr i) [b])) = enc (enc [!b] (enc T (enc C (tr i)))) [] := by
  unfold pcB
  rw [sE_enc, sE_enc, fE_enc, fE_enc, fET_enc, wR_enc, fET_enc, negb_val]

theorem cf_pcB : CompF IsPc pcB := by
  have hE : forall z, IsPc z -> IsE z := fun z h =>
    match h with
    | Exists.intro ctx (Exists.intro i (Exists.intro u e)) => Exists.intro ctx (Exists.intro _ e)
  have hE1 : forall z, IsPc z -> IsE (sE z) := fun z h =>
    match h with
    | Exists.intro ctx (Exists.intro i (Exists.intro u e)) => by
      rw [e, sE_enc]; exact Exists.intro (tr i) (Exists.intro u rfl)
  have cF : CompF IsPc fE := cf_mono IsE IsPc fE cf_fst hE
  have cS : CompF IsPc sE := cf_mono IsE IsPc sE cf_drop hE
  have cI : CompF IsPc (fun z => fE (sE z)) := cf_comp IsPc IsE sE fE cS cf_fst hE1
  have cU : CompF IsPc (fun z => sE (sE z)) := cf_comp IsPc IsE sE sE cS cf_drop hE1
  have cT : CompF IsPc (fun z => fET (fE z)) :=
    cf_comp IsPc (fun _ => True) fE fET cF cf_fET (fun _ _ => True.intro)
  have cW : CompF IsPc (fun z => wR (fE z)) :=
    cf_comp IsPc (fun _ => True) fE wR cF cf_wR (fun _ _ => True.intro)
  have cC : CompF IsPc (fun z => fET (wR (fE z))) :=
    cf_comp IsPc (fun _ => True) _ fET cW cf_fET (fun _ _ => True.intro)
  exact cf_cons2 IsPc _ _ (cf_cons2 IsPc _ _ (cf_negb IsPc _ cU)
    (cf_cons2 IsPc _ _ cT (cf_cons2 IsPc _ _ cC cI))) (cf_nil IsPc)

theorem wc_app {α : Type} (B : List α) (tl : List (Bool × α)) : forall (A : List α) (p : List Bool),
    A.length <= p.length -> wc (A ++ B) p tl = wc A p (wc B (dp A.length p) tl)
  | [], p, _ => by
    show wc B p tl = wc B (dp 0 p) tl
    rw [dp0]
  | _ :: _, [], h => absurd h (Nat.not_succ_le_zero _)
  | a :: A, q :: p, h => by
    show (!q, a) :: wc (A ++ B) p tl = (!q, a) :: wc A p (wc B (dp A.length p) tl)
    rw [wc_app B tl A p (Nat.le_of_succ_le_succ h)]

/-- A block of a window clause is the concatenation of computed pieces. -/
theorem block_enc (L t c : Nat) (tl : List (Bool × V)) : forall (k i : Nat) (q : List Bool), k <= q.length ->
    encCl L (wc (readV t c i k) q tl) =
      mcat pcB (enc (binB L t) (enc (binB L c) [])) q i k ++ encCl L tl
  | 0, _, _, _ => rfl
  | _ + 1, _, [], h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, i, b :: q, h => by
    show litP L (!b, (t, (c, i))) ++ encCl L (wc (readV t c (i + 1) k) q tl) =
      (pcB (enc (enc (binB L t) (enc (binB L c) [])) (enc (tr i) (tk 1 (b :: q)))) ++
        mcat pcB (enc (binB L t) (enc (binB L c) [])) (dp 1 (b :: q)) (i + 1) k) ++ encCl L tl
    have e1 : tk 1 (b :: q) = [b] := by
      show b :: tk 0 q = [b]
      rw [Found.Pnp241.tk0]
    have e2 : dp 1 (b :: q) = q := dp0 q
    rw [e1, e2, pcB_val, block_enc L t c tl k (i + 1) q (Nat.le_of_succ_le_succ h), app_assoc']
    rfl

end Found.Pnp270

#print axioms Found.Pnp270.encCl_app
#print axioms Found.Pnp270.negb_val
#print axioms Found.Pnp270.cf_negb
#print axioms Found.Pnp270.pcB_val
#print axioms Found.Pnp270.cf_pcB
#print axioms Found.Pnp270.wc_app
#print axioms Found.Pnp270.block_enc
