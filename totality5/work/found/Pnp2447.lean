/-
  T330 piece 2447. found/Pnp2447 -- the ACC0 formula evaluator is polynomial-time computable (M8, evaluator step 4).

  On z = enc c x the machine of Pnp2316 is started in mode F on the code c with the empty stack and run for
  N = |c| + |c| + 3 steps through the encoded step gE (iter_run). The size bound of Pnp2446 keeps every encoded
  state below a fixed polynomial in |z| (traj), so the run is CompF on IsE (cf_run, by Owf229.cf_iterG). The machine
  needs stF f + 1 steps on encA f r (eval_desc) and stF f + 2|r| <= 2|encA f r| (st_le), after which the done state
  is a fixed point (run_done). So evO z = vO (run) is CompF and evO (enc (encA f r) x) = b2u (evA (asg x) f)
  (evO_val).
    * step_le, st_le, stL_le, iter_run, ms_run, run_done, jl, st0, x0, cf_x0, cf_jf, ar10, traj, cf_run, evO, cf_evO,
      evO_val.
  CIC dependence: none.
-/
import found.Pnp2446
import found.Pnp968

namespace Found.Pnp2447

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE fE sE fE_enc sE_enc cf_fst cf_drop)
open Found.Owf222 (cf_nil)
open Found.Owf274 (cf_app2)
open Found.Pnp271 (cf_const)
open Found.Pnp2439 (cf_lenOf)
open Found.Pnp815 (AF AFL evA)
open Found.Pnp821 (encA encAL)
open Found.Pnp760 (unA)
open Found.Pnp191 (asg)
open Found.Pnp2316 (St Md Fr stepE runE run_add stF stL eval_desc)
open Found.Pnp2444
open Found.Pnp2445 (ES cf_gE gE_ES cf_mkS cf_vO)
open Found.Pnp2446 (ms ms_step encS_len le_of_add)

theorem step_le {A B : Nat} (k j C D : Nat) (h : A <= B) (e1 : C = A + k) (e2 : B + k + j = D) : C <= D := by
  rw [e1, <- e2]
  exact Nat.le_trans (Nat.add_le_add_right h k) (Nat.le_add_right _ _)

mutual
theorem st_le : forall (f : AF) (r : List Bool), stF f + r.length + r.length <= (encA f r).length + (encA f r).length
  | .var i, r => by
    have h := Found.Pnp968.len_unA r i
    show 1 + r.length + r.length <= (unA i r).length + 1 + 1 + ((unA i r).length + 1 + 1)
    exact step_le 1 3 _ _ (Nat.add_le_add h h) (by lib_nat) (by lib_nat)
  | .neg f, r => by
    have ih := st_le f r
    show stF f + 2 + r.length + r.length <= (encA f r).length + 1 + 1 + ((encA f r).length + 1 + 1)
    exact step_le 2 2 _ _ ih (by lib_nat) (by lib_nat)
  | .andG l, r => by
    have ih := stL_le l r
    show stL l + 1 + r.length + r.length <= (encAL l r).length + 1 + 1 + 1 + ((encAL l r).length + 1 + 1 + 1)
    exact step_le 1 5 _ _ ih (by lib_nat) (by lib_nat)
  | .orG l, r => by
    have ih := stL_le l r
    show stL l + 1 + r.length + r.length <= (encAL l r).length + 1 + 1 + 1 + ((encAL l r).length + 1 + 1 + 1)
    exact step_le 1 5 _ _ ih (by lib_nat) (by lib_nat)
  | .modG m l, r => by
    have ih := stL_le l r
    have h := Found.Pnp968.len_unA (encAL l r) m
    show stL l + 1 + r.length + r.length <= (unA m (encAL l r)).length + 1 + 1 + ((unA m (encAL l r)).length + 1 + 1)
    exact Nat.le_trans (step_le 1 3 _ _ ih (by lib_nat) rfl) (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right h 1) 1) (Nat.add_le_add_right (Nat.add_le_add_right h 1) 1))
      0 |> fun q => Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_trans q (Nat.le_of_eq (by lib_nat))))
theorem stL_le : forall (l : AFL) (r : List Bool), stL l + r.length + r.length <= (encAL l r).length + (encAL l r).length
  | .nil, r => by
    show 1 + r.length + r.length <= r.length + 1 + (r.length + 1)
    exact le_of_add _ _ 1 (by lib_nat)
  | .cons f l, r => by
    have ih1 := st_le f (encAL l r)
    have ih2 := stL_le l r
    show stL l + (stF f + 2) + r.length + r.length <= (encA f (encAL l r)).length + 1 + ((encA f (encAL l r)).length + 1)
    have e1 : stL l + (stF f + 2) + r.length + r.length = stL l + r.length + r.length + stF f + 2 := by lib_nat
    have e2 : (encAL l r).length + (encAL l r).length + stF f + 2 = stF f + (encAL l r).length + (encAL l r).length + 2 := by
      lib_nat
    have e3 : (encA f (encAL l r)).length + (encA f (encAL l r)).length + 2 =
        (encA f (encAL l r)).length + 1 + ((encA f (encAL l r)).length + 1) := by lib_nat
    rw [e1]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right ih2 (stF f)) 2)
      (Nat.le_trans (Nat.le_of_eq e2) (Nat.le_trans (Nat.add_le_add_right ih1 2) (Nat.le_of_eq e3)))
end

theorem iter_run (x : List Bool) : forall (i : Nat) (st : St), iterL gE i (encS x st) = encS x (runE x i st)
  | 0, _ => rfl
  | i + 1, st => by
    show iterL gE i (gE (encS x st)) = encS x (runE x i (stepE x st))
    rw [gE_ok]
    exact iter_run x i _

theorem ms_run (x : List Bool) : forall (i : Nat) (st : St), ms (runE x i st) <= ms st + (x.length + 1) * i
  | 0, _ => Nat.le_refl _
  | i + 1, st => by
    show ms (runE x i (stepE x st)) <= ms st + ((x.length + 1) * i + (x.length + 1))
    refine Nat.le_trans (ms_run x i _) (Nat.le_trans (Nat.add_le_add_right (ms_step x st) _) (Nat.le_of_eq ?_))
    lib_nat

theorem run_done (x : List Bool) (v : Bool) (r : List Bool) : forall i : Nat,
    runE x i (St.mk (.done v) r []) = St.mk (.done v) r []
  | 0 => rfl
  | i + 1 => run_done x v r i

/-- Number of steps: |c| + |c| + 3. -/
def jl (z : List Bool) : Nat := (fE z ++ (fE z ++ tr 3)).length

def st0 (c : List Bool) : St := St.mk .F c []

def x0 (z : List Bool) : List Bool := mkS (tr 0) [] (fE z) botS (sE z)

theorem x0_eq (c x : List Bool) : x0 (enc c x) = encS x (st0 c) := by
  show mkS (tr 0) [] (fE (enc c x)) botS (sE (enc c x)) = _
  rw [fE_enc, sE_enc]
  rfl

theorem cf_x0 : CompF IsE x0 :=
  cf_mkS _ _ _ _ _ (cf_const IsE (tr 0)) (cf_nil IsE) cf_fst (cf_const IsE botS) cf_drop

theorem cf_jf : CompF IsE (fun z => tr (jl z)) :=
  cf_lenOf IsE _ (cf_app2 IsE _ _ cf_fst (cf_app2 IsE _ _ cf_fst (cf_const IsE (tr 3))))

theorem jl_eq (c x : List Bool) : jl (enc c x) = c.length + (c.length + 3) := by
  show (fE (enc c x) ++ (fE (enc c x) ++ tr 3)).length = _
  rw [fE_enc, Found.Pnp2398.len_appG, Found.Pnp2398.len_appG]
  rfl

def BT : PE := .add (.mul (.c 52) (.add .x (.mul (.add .x (.c 1)) (.add (.add .x .x) (.c 3))))) (.add (.mul (.c 2) .x) (.c 80))

theorem ar10 (c x n i : Nat) (hc : c <= n) (hx : x <= n) (hi : i <= n + n + 3) :
    52 * (c + 0 + (x + 1) * i) + 2 * x + 80 <= 52 * (n + (n + 1) * (n + n + 3)) + (2 * n + 80) := by
  have h1 : (x + 1) * i <= (n + 1) * (n + n + 3) := Nat.mul_le_mul (Nat.add_le_add_right hx 1) hi
  have h2 : c + 0 + (x + 1) * i <= n + (n + 1) * (n + n + 3) := Nat.add_le_add hc h1
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 52 h2) (Nat.mul_le_mul_left 2 hx)) 80) ?_
  exact Nat.le_of_eq (by lib_nat)

theorem traj (z : List Bool) (hz : IsE z) (i : Nat) (hi : i < jl z) :
    ES (iterL gE i (x0 z)) /\ (iterL gE i (x0 z)).length <= pe BT z.length := by
  have ⟨c, x, e⟩ := hz
  rw [e] at hi
  rw [e, x0_eq, iter_run]
  refine ⟨⟨x, _, rfl⟩, ?_⟩
  rw [jl_eq] at hi
  have hz : (enc c x).length = c.length + c.length + 2 + x.length := Found.Owf140.enc_len c x
  have hc : c.length <= (enc c x).length := by
    rw [hz]
    exact le_of_add _ _ (c.length + 2 + x.length) (by lib_nat)
  have hx : x.length <= (enc c x).length := by
    rw [hz]
    exact le_of_add _ _ (c.length + c.length + 2) (by lib_nat)
  have hi2 : i <= (enc c x).length + (enc c x).length + 3 :=
    Nat.le_trans (Nat.le_of_lt hi) (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
      (Nat.add_le_add_right (Nat.add_le_add hc hc) 3))
  refine Nat.le_trans (encS_len x _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 52 (ms_run x i (st0 c))) _) _) ?_
  exact ar10 c.length x.length _ i hc hx hi2

theorem cf_run : CompF IsE (fun z => iterL gE (jl z) (x0 z)) :=
  Found.Owf229.cf_iterG IsE ES gE x0 (fun z => tr (jl z)) jl cf_gE cf_x0 cf_jf (fun _ _ => rfl) BT traj

/-- The evaluator output: [true] or [] for the value of the formula. -/
def evO (z : List Bool) : List Bool := vO (iterL gE (jl z) (x0 z))

theorem cf_evO : CompF IsE evO := cf_comp IsE ES _ vO cf_run cf_vO (fun z hz => by
  have ⟨c, x, e⟩ := hz
  rw [e, x0_eq, iter_run]
  exact ⟨x, _, rfl⟩)

theorem evO_val (f : AF) (r x : List Bool) : evO (enc (encA f r) x) = b2u (evA (asg x) f) := by
  show vO (iterL gE (jl (enc (encA f r) x)) (x0 (enc (encA f r) x))) = _
  rw [x0_eq, iter_run, jl_eq]
  have hs := st_le f r
  have hle : stF f + 1 <= (encA f r).length + ((encA f r).length + 3) := Nat.le_trans (Nat.add_le_add_right
        (Nat.le_trans (Nat.le_add_right (stF f) (r.length + r.length))
          (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ _ _).symm) hs)) 1)
        (le_of_add _ _ 2 (by lib_nat))
  have ⟨d, hk⟩ := Nat.le.dest hle
  rw [<- hk, run_add]
  show vO (encS x (runE x _ (runE x (stF f + 1) (St.mk .F (encA f r) [])))) = _
  rw [eval_desc, run_done]
  exact (pjS _ _ _ _ _).2.1

end Found.Pnp2447

#print axioms Found.Pnp2447.step_le
#print axioms Found.Pnp2447.st_le
#print axioms Found.Pnp2447.stL_le
#print axioms Found.Pnp2447.iter_run
#print axioms Found.Pnp2447.ms_run
#print axioms Found.Pnp2447.run_done
#print axioms Found.Pnp2447.x0_eq
#print axioms Found.Pnp2447.cf_x0
#print axioms Found.Pnp2447.cf_jf
#print axioms Found.Pnp2447.jl_eq
#print axioms Found.Pnp2447.ar10
#print axioms Found.Pnp2447.traj
#print axioms Found.Pnp2447.cf_run
#print axioms Found.Pnp2447.cf_evO
#print axioms Found.Pnp2447.evO_val
