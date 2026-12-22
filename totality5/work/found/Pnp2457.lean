/-
  T330 piece 2457. found/Pnp2457 -- a loop computed on every input (M8, BF of phi0 step 1).

  The loop state enc P (enc c []) carries a padding P and a core c. One step stT g replaces c by g c cut to |P| bits,
  so every iterate is enc P (enc c' []) with |c'| <= |P| (iterT_shape) whatever the input, and the loop is computed on
  all inputs whose padding is polynomially long (cf_loopT; no invariant of the core is needed). When the first i
  iterates of g on c are at most |P| long, nothing is cut and the loop gives iterL g i c (iterT_val).
    * tk_big, tk_le, stT, stT_enc, iterT_shape, iterT_val, cf_stT, cf_loopT.
  CIC dependence: none.
-/
import found.Pnp2456

namespace Found.Pnp2457

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_cons2)
open Found.Owf275 (cf_tk2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp266 (wR wR_enc cf_wR)

theorem tk_big : forall (n : Nat) (w : List Bool), w.length <= n -> tk n w = w
  | 0, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, [], _ => rfl
  | n + 1, b :: w, h => congrArg (List.cons b) (tk_big n w (Nat.le_of_succ_le_succ h))

theorem tk_le : forall (n : Nat) (w : List Bool), (tk n w).length <= n
  | 0, [] => Nat.le_refl 0
  | 0, _ :: _ => Nat.le_refl 0
  | _ + 1, [] => Nat.zero_le _
  | n + 1, _ :: w => Nat.succ_le_succ (tk_le n w)

/-- One step: the core goes through g and is cut to the padding length. -/
def stT (g : List Bool -> List Bool) (z : List Bool) : List Bool :=
  enc (fET z) (enc (tk (fET z).length (g (fET (wR z)))) [])

theorem stT_enc (g : List Bool -> List Bool) (P c : List Bool) :
    stT g (enc P (enc c [])) = enc P (enc (tk P.length (g c)) []) := by
  unfold stT
  rw [fET_enc, wR_enc, fET_enc]

theorem iterT_shape (g : List Bool -> List Bool) (P : List Bool) : forall (i : Nat) (c : List Bool), c.length <= P.length ->
    Exists fun c' : List Bool => iterL (stT g) i (enc P (enc c [])) = enc P (enc c' []) /\ c'.length <= P.length
  | 0, c, h => ⟨c, rfl, h⟩
  | i + 1, c, _ => by
    show Exists fun c' : List Bool => iterL (stT g) i (stT g (enc P (enc c []))) = enc P (enc c' []) /\ _
    rw [stT_enc]
    exact iterT_shape g P i _ (tk_le _ _)

theorem iterT_val (g : List Bool -> List Bool) (P : List Bool) : forall (i : Nat) (c : List Bool),
    (forall k, k < i -> (iterL g (k + 1) c).length <= P.length) ->
    iterL (stT g) i (enc P (enc c [])) = enc P (enc (iterL g i c) [])
  | 0, _, _ => rfl
  | i + 1, c, h => by
    show iterL (stT g) i (stT g (enc P (enc c []))) = enc P (enc (iterL g i (g c)) [])
    have h0 : (g c).length <= P.length := h 0 (Nat.zero_lt_succ i)
    rw [stT_enc, tk_big _ _ h0]
    exact iterT_val g P i (g c) (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))

theorem cf_stT (g : List Bool -> List Bool) (cg : CompF (fun _ => True) g) : CompF (fun _ => True) (stT g) := by
  have cL : CompF (fun _ => True) (fun z => tr (fET z).length) :=
    cf_comp _ (fun _ => True) fET (fun y => tr y.length) cf_fET (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have cW : CompF (fun _ => True) (fun z => fET (wR z)) :=
    cf_comp _ (fun _ => True) wR fET cf_wR cf_fET (fun _ _ => True.intro)
  have cG : CompF (fun _ => True) (fun z => g (fET (wR z))) :=
    cf_comp _ (fun _ => True) _ g cW cg (fun _ _ => True.intro)
  have cT : CompF (fun _ => True) (fun z => tk (fET z).length (g (fET (wR z)))) :=
    cf_tk2 _ _ _ cL cG (fun z => (fET z).length) (fun _ _ => rfl)
  exact cf_cons2 _ _ _ cf_fET (cf_cons2 _ _ _ cT (cf_nil _))

theorem len_st (P c : List Bool) (X : Nat) (hP : P.length <= X) (hc : c.length <= P.length) :
    (enc P (enc c [])).length <= 4 * X + 4 := by
  rw [Found.Owf140.enc_len, Found.Owf140.enc_len]
  have hc' := Nat.le_trans hc hP
  have h1 : P.length + P.length + 2 + (c.length + c.length + 2 + ([] : List Bool).length) <= X + X + 2 + (X + X + 2 + 0) :=
    Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hP hP) 2)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hc' hc') 2) 0)
  exact Nat.le_trans h1 (Nat.le_of_eq (by lib_nat))

/-- **The truncated loop is computed** on every input with a polynomial padding. -/
theorem cf_loopT (g : List Bool -> List Bool) (cg : CompF (fun _ => True) g) (R : List Bool -> Prop)
    (p0 c0 jf : List Bool -> List Bool) (jl : List Bool -> Nat) (cp : CompF R p0) (cc : CompF R c0) (cj : CompF R jf)
    (hjn : forall z, R z -> jf z = tr (jl z)) (B : PE) (hp : forall z, R z -> (p0 z).length <= pe B z.length)
    (hc : forall z, R z -> (c0 z).length <= (p0 z).length) :
    CompF R (fun z => iterL (stT g) (jl z) (enc (p0 z) (enc (c0 z) []))) :=
  Found.Owf229.cf_iterG R (fun _ => True) (stT g) (fun z => enc (p0 z) (enc (c0 z) [])) jf jl (cf_stT g cg)
    (cf_cons2 _ _ _ cp (cf_cons2 _ _ _ cc (cf_nil _))) cj hjn (.add (.mul (.c 4) B) (.c 4))
    (fun z hz i _ => by
      have ⟨c', e, hl⟩ := iterT_shape g (p0 z) i (c0 z) (hc z hz)
      rw [e]
      exact ⟨True.intro, len_st (p0 z) c' _ (hp z hz) hl⟩)

end Found.Pnp2457

#print axioms Found.Pnp2457.tk_big
#print axioms Found.Pnp2457.tk_le
#print axioms Found.Pnp2457.stT_enc
#print axioms Found.Pnp2457.iterT_shape
#print axioms Found.Pnp2457.iterT_val
#print axioms Found.Pnp2457.cf_stT
#print axioms Found.Pnp2457.len_st
#print axioms Found.Pnp2457.cf_loopT
