/-
  T330 piece 295. found/Pnp295 -- the meaning of a succinct CNF (route W, step W4c (2)).

  A succinct CNF is a clause generator Gen (index z |-> Option string) and a width L. A string c
  stands for the clause cl when c = encCl L cl (Pnp270) and every time and cell of cl is below 2^L
  (InR L cl); then cl is the only such clause (encCl_inj: binary fields below 2^L, unary bits,
  self-delimiting pairs). SSem Gen L holds when one assignment makes every clause that some index
  generates true; indices that generate nothing, or a string that is no clause, add nothing.
  ssem_iff: if every clause of a CNF F is in range and generated, and every generated string is a
  clause of F or the tautology taut, then SSem Gen L holds exactly when F is satisfiable.
    * InR, taut, SSem, clv_taut, cnfv_all, all_cnfv, enc_ne_nil, fst_eq, binB_inj, lit_inj, encCl_cons,
      encCl_inj, ssem_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp294
import found.Pnp273
import found.Owf318
import found.Owf298

namespace Found.Pnp295

open Found.Pnp4 (enc)
open Found.Pnp8 (clv cnfv litv pol)
open Found.Pnp9 (V pow2)
open Found.Pnp23 (tr)
open Found.Pnp237 (Mem)
open Found.Pnp270 (litE litP encCl)
open Found.Owf219 (unE unE_enc)
open Found.Owf308 (binB binB_val)

/-- Every time and cell of the clause is below 2^L. -/
def InR (L : Nat) : List (Bool × V) -> Prop
  | [] => True
  | l :: ls => l.2.1 < pow2 L /\ l.2.2.1 < pow2 L /\ InR L ls

def taut : List (Bool × V) := [(true, (0, (0, 0))), (false, (0, (0, 0)))]

/-- The succinct CNF given by Gen and L is satisfiable. -/
def SSem (Gen : List Bool -> Option (List Bool)) (L : Nat) : Prop :=
  Exists fun s : V -> Bool => forall z c cl, Gen z = some c -> c = encCl L cl -> InR L cl -> clv s cl = true

theorem clv_taut (s : V -> Bool) : clv s taut = true := by
  show (pol true (s (0, (0, 0))) || (pol false (s (0, (0, 0))) || false)) = true
  cases s (0, (0, 0)) <;> rfl

theorem cnfv_all (s : V -> Bool) : forall F : List (List (Bool × V)), cnfv s F = true ->
    forall cl, Mem cl F -> clv s cl = true
  | [], _, _, h => nomatch h
  | c :: F, h, cl, hm => by
    cases hm with
    | inl e => rw [e]; exact Found.Pnp8.and_l h
    | inr hm' => exact cnfv_all s F (Found.Pnp8.and_r h) cl hm'

theorem all_cnfv (s : V -> Bool) : forall F : List (List (Bool × V)),
    (forall cl, Mem cl F -> clv s cl = true) -> cnfv s F = true
  | [], _ => rfl
  | c :: F, h => by
    show (clv s c && cnfv s F) = true
    rw [h c (Or.inl rfl), all_cnfv s F (fun cl hm => h cl (Or.inr hm))]
    rfl

theorem enc_ne_nil : forall (x w : List Bool), enc x w = [] -> False
  | [], w, h => by
    have h' : true :: true :: w = [] := h
    exact nomatch h'
  | b :: x, w, h => by
    have h' : false :: b :: (Found.Pnp4.dbl x ++ (true :: true :: w)) = [] := h
    exact nomatch h'

theorem fst_eq {x w x' w' : List Bool} (h : enc x w = enc x' w') : x = x' /\ w = w' := by
  have e := congrArg unE h
  rw [unE_enc, unE_enc] at e
  exact And.intro (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem binB_inj (L a b : Nat) (ha : a < pow2 L) (hb : b < pow2 L) (h : binB L a = binB L b) : a = b := by
  have e := congrArg Found.Owf295.val h
  rw [binB_val L a ha, binB_val L b hb] at e
  exact e

theorem lit_inj (L : Nat) (l l' : Bool × V) (h1 : l.2.1 < pow2 L) (h2 : l.2.2.1 < pow2 L)
    (h1' : l'.2.1 < pow2 L) (h2' : l'.2.2.1 < pow2 L) (h : litE L l = litE L l') : l = l' := by
  have ⟨es, r1⟩ := fst_eq h
  have ⟨et, r2⟩ := fst_eq r1
  have ⟨ej, eb⟩ := fst_eq r2
  have es' : l.1 = l'.1 := congrArg (fun u => Found.Pnp7.nthd u 0) es
  have et' := binB_inj L _ _ h1 h1' et
  have ej' := binB_inj L _ _ h2 h2' ej
  have eb' := Found.Owf298.tr_inj _ _ eb
  cases l with
  | mk a v =>
    cases v with
    | mk t cj =>
      cases cj with
      | mk j b =>
        cases l' with
        | mk a' v' =>
          cases v' with
          | mk t' cj' =>
            cases cj' with
            | mk j' b' =>
              cases es'
              cases et'
              cases ej'
              cases eb'
              rfl

theorem encCl_cons (L : Nat) (l : Bool × V) (ls : List (Bool × V)) :
    encCl L (l :: ls) = enc (litE L l) (encCl L ls) :=
  Found.Owf318.enc_app (litE L l) (encCl L ls)

theorem encCl_inj (L : Nat) : forall (cl cl' : List (Bool × V)), InR L cl -> InR L cl' ->
    encCl L cl = encCl L cl' -> cl = cl'
  | [], [], _, _, _ => rfl
  | [], l' :: ls', _, _, h => by
    rw [encCl_cons] at h
    exact False.elim (enc_ne_nil _ _ h.symm)
  | l :: ls, [], _, _, h => by
    rw [encCl_cons] at h
    exact False.elim (enc_ne_nil _ _ h)
  | l :: ls, l' :: ls', hr, hr', h => by
    rw [encCl_cons, encCl_cons] at h
    have ⟨e1, e2⟩ := fst_eq h
    rw [lit_inj L l l' hr.1 hr.2.1 hr'.1 hr'.2.1 e1, encCl_inj L ls ls' hr.2.2 hr'.2.2 e2]

theorem ssem_iff (Gen : List Bool -> Option (List Bool)) (L : Nat) (F : List (List (Bool × V)))
    (hA : forall cl, Mem cl F -> InR L cl /\ Exists fun z => Gen z = some (encCl L cl))
    (hB : forall z c, Gen z = some c -> (Exists fun cl0 => Mem cl0 F /\ c = encCl L cl0) \/ c = encCl L taut)
    (ht : InR L taut) :
    SSem Gen L <-> Exists fun s : V -> Bool => cnfv s F = true := by
  apply Iff.intro
  · intro h
    have ⟨s, hs⟩ := h
    refine Exists.intro s (all_cnfv s F (fun cl hm => ?_))
    have ⟨hr, z, hz⟩ := hA cl hm
    exact hs z _ cl hz rfl hr
  · intro h
    have ⟨s, hs⟩ := h
    refine Exists.intro s (fun z c cl hz hc hr => ?_)
    cases hB z c hz with
    | inl h1 =>
      have ⟨cl0, hm, e⟩ := h1
      have e' : cl = cl0 := encCl_inj L cl cl0 hr (hA cl0 hm).1 (hc.symm.trans e)
      rw [e']
      exact cnfv_all s F hs cl0 hm
    | inr h2 =>
      have e' : cl = taut := encCl_inj L cl taut hr ht (hc.symm.trans h2)
      rw [e']
      exact clv_taut s

end Found.Pnp295

#print axioms Found.Pnp295.clv_taut
#print axioms Found.Pnp295.cnfv_all
#print axioms Found.Pnp295.all_cnfv
#print axioms Found.Pnp295.enc_ne_nil
#print axioms Found.Pnp295.fst_eq
#print axioms Found.Pnp295.binB_inj
#print axioms Found.Pnp295.lit_inj
#print axioms Found.Pnp295.encCl_cons
#print axioms Found.Pnp295.encCl_inj
#print axioms Found.Pnp295.ssem_iff
