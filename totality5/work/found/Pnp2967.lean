/-
  T330 piece 2967. found/Pnp2967 -- cell 3, step C3-7 (s3, VL4b): the interpreter theorem for the language VL.
  Iterating the code step follows the machine (iter_cS). A stopped machine stays stopped (run_halt), so running
  longer than the step count d of a big-step evaluation keeps the result (run_ge). Then vl_comp: if the argument
  code is computed, the big-step semantics evaluates e on it in d <= pe Q |z| steps, and every machine state up to step
  d has code length at most pe B |z|, then the result code cV w is computed (one register program, iterating the code
  step pe Q |z| times from the start state and reading the value off the final state).
    * iter_cS, run_halt, le_ex, run_ge, run_after, vl_comp.
  CIC dependence: none.
-/
import found.Pnp2966
import found.Owf229
namespace Found.Pnp2967
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF fE sE fE_enc sE_enc cf_comp cf_ext cf_id)
open Found.Owf220 (IsU cf_poly)
open Found.Pnp2963
open Found.Pnp2964
open Found.Pnp2965
open Found.Pnp2966 (T cF cS2 cf_stepC)

theorem iter_cS (P : List E) : forall (i : Nat) (s : St), iterL (stepC P) i (cS s) = cS (run P i s)
  | 0, _ => rfl
  | i + 1, s => by
    show iterL (stepC P) i (stepC P (cS s)) = cS (run P i (mstep P s))
    rw [stepC_ok P s]
    exact iter_cS P i (mstep P s)

theorem run_halt (P : List E) (vs : List V) : forall m : Nat, run P m ([], vs) = ([], vs)
  | 0 => rfl
  | m + 1 => run_halt P vs m

theorem le_ex {a b : Nat} (h : a <= b) : Exists fun m => b = a + m := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    have ⟨m, hm⟩ := ih
    exact ⟨m + 1, by rw [hm]; rfl⟩

theorem run_ge (P : List E) (s : St) (d D : Nat) (w : V) (h : run P d s = ([], [w])) (hD : d <= D) :
    run P D s = ([], [w]) := by
  have ⟨m, hm⟩ := le_ex hD
  rw [hm, run_add, h]
  exact run_halt P [w] m

/-- every state after the stop equals the state at the stop. -/
theorem run_after (P : List E) (s : St) (d i : Nat) (w : V) (h : run P d s = ([], [w])) :
    Or (i <= d) (run P i s = run P d s) := by
  cases Nat.lt_or_ge d i with
  | inl hlt => exact Or.inr ((run_ge P s d i w h (Nat.le_of_lt hlt)).trans h.symm)
  | inr hge => exact Or.inl hge

/-- **The interpreter theorem.** -/
theorem vl_comp (P : List E) (e : E) (R : List Bool -> Prop) (X : List Bool -> List Bool) (xin wout : List Bool -> V)
    (dz n : List Bool -> Nat) (Q B : PE) (cX : CompF R X) (hX : forall z, R z -> X z = cV (xin z))
    (hev : forall z, R z -> ev P (n z) (xin z) e = some (wout z, dz z)) (hd : forall z, R z -> dz z <= pe Q z.length)
    (hb : forall z, R z -> forall i, i <= dz z -> (cS (run P i ([.ev e (xin z)], []))).length <= pe B z.length) :
    CompF R (fun z => cV (wout z)) := by
  have cx0 : CompF R (fun z => enc (enc (evK (cE e) (X z)) NIL) NIL) :=
    Found.Owf274.cf_cons2 R _ _ (Found.Owf274.cf_cons2 R _ _ (Found.Owf274.cf_cons2 R _ _ (Found.Pnp271.cf_const R (tr 0))
      (Found.Owf274.cf_cons2 R _ _ (Found.Pnp271.cf_const R (cE e)) cX)) (Found.Pnp271.cf_const R NIL))
      (Found.Pnp271.cf_const R NIL)
  have hx0 : forall z, R z -> enc (enc (evK (cE e) (X z)) NIL) NIL = cS ([.ev e (xin z)], []) := by
    intro z hz
    rw [hX z hz]
    rfl
  have cJ : CompF R (fun z => tr (pe Q (tr z.length).length)) :=
    cf_comp R IsU (fun z => tr z.length) _ (Found.Owf222.cf_len R) (cf_poly Q) (fun z _ => Exists.intro _ rfl)
  have hfin : forall z, R z -> run P (pe Q (tr z.length).length) ([.ev e (xin z)], []) = ([], [wout z]) := by
    intro z hz
    rw [tr_len]
    exact run_ge P _ (dz z) _ (wout z) (ad_top P (n z) (xin z) e (wout z) (dz z) (hev z hz)) (hd z hz)
  have cI := Found.Owf229.cf_iterG R T (stepC P) (fun z => enc (enc (evK (cE e) (X z)) NIL) NIL)
    (fun z => tr (pe Q (tr z.length).length)) (fun z => pe Q (tr z.length).length) (cf_stepC P) cx0 cJ (fun _ _ => rfl) B
    (by
      intro z hz i _
      refine And.intro True.intro ?_
      rw [hx0 z hz, iter_cS]
      cases run_after P ([.ev e (xin z)], []) (dz z) i (wout z) (ad_top P (n z) (xin z) e (wout z) (dz z) (hev z hz)) with
      | inl hle => exact hb z hz i hle
      | inr heq =>
        rw [heq]
        exact hb z hz (dz z) (Nat.le_refl _))
  have cR := cf_comp R T _ (fun y => fE (sE y)) cI (cF _ (cS2 _ (cf_id T))) (fun _ _ => True.intro)
  refine cf_ext R _ _ cR ?_
  intro z hz
  show cV (wout z) = fE (sE (iterL (stepC P) (pe Q (tr z.length).length) (enc (enc (evK (cE e) (X z)) NIL) NIL)))
  rw [hx0 z hz, iter_cS, hfin z hz]
  show cV (wout z) = fE (sE (enc NIL (enc (cV (wout z)) NIL)))
  rw [sE_enc, fE_enc]

end Found.Pnp2967

#print axioms Found.Pnp2967.iter_cS
#print axioms Found.Pnp2967.run_halt
#print axioms Found.Pnp2967.le_ex
#print axioms Found.Pnp2967.run_ge
#print axioms Found.Pnp2967.run_after
#print axioms Found.Pnp2967.vl_comp
