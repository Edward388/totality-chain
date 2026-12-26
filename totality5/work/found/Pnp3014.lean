/-
  T330 piece 3014. found/Pnp3014 -- cell 3, step C3-7 (s3, TL6q): value bounds for indT.
  indT q (the indicator list of a path) satisfies VB W when |q| <= n, 8 <= W and the code of 2^n entries at most 1,
  cL 1 (2^n), is at most W (vb_ind). Every accumulator is indL of a suffix (lrec_ind of Pnp2996), with entries at most
  1 (ind_allB) and length 2^|suffix| <= 2^n; both branches of the ite are bounded (stepI).
    * ind_allB, ic, hsI, stepI, vb_ind.
  CIC dependence: none.
-/
import found.Pnp3013
namespace Found.Pnp3014
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986
open Found.Pnp2987 (lrec_congr)
open Found.Pnp2989 (appT den_app)
open Found.Pnp2995 (zerosOf indL len_ind len_zeros)
open Found.Pnp2996 (zerosT indT den_zeros den_ind lrec_ind)
open Found.Pnp2999 (nil_len)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3002 (nb bb)
open Found.Pnp3003 (vb_app)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL codeL allB_app allB_mono)
open Found.Pnp3009 (cL_mono)
open Found.Pnp3012 (zeros_allB pw_mono vb_zeros)

theorem ind_allB : forall u : List Bool, allB 1 (indL u)
  | [] => ⟨Nat.le_refl 1, True.intro⟩
  | false :: u => allB_app 1 _ _ (ind_allB u) (allB_mono 0 1 (Nat.zero_le 1) _ (zeros_allB _))
  | true :: u => allB_app 1 _ _ (allB_mono 0 1 (Nat.zero_le 1) _ (zeros_allB _)) (ind_allB u)

theorem ic (n W : Nat) (hW : cL 1 (2 ^ n) <= W) (u : List Bool) (hu : u.length <= n) :
    (cV (vcL (vc .nat) (indL u))).length <= W :=
  Nat.le_trans (codeL 1 (2 ^ n) _ (ind_allB u) (Nat.le_trans (Nat.le_of_eq (len_ind u)) (pw_mono hu))) hW

theorem hsI {G : List Ty} (r : Env G) (b : Bool) (tl : List Bool) (acc : List Nat) :
    den (G := Ty.list Ty.nat :: Ty.bool :: Ty.list Ty.bool :: G)
      (.ite (.var (.s .z)) (appT (zerosT (.var .z)) (.var .z)) (appT (.var .z) (zerosT (.var .z))))
      (Env.cons acc (Env.cons b (Env.cons tl r)))
    = bite (zerosOf acc ++ acc) (acc ++ zerosOf acc) b := by
  show bite (den (appT (zerosT (.var .z)) (.var .z)) _) (den (appT (.var .z) (zerosT (.var .z))) _) b = _
  rw [den_app, den_app, den_zeros]
  rfl

theorem stepI {G : List Ty} (n W : Nat) (h8 : 8 <= W) (hW : cL 1 (2 ^ n) <= W) (acc : List Nat) (b : Bool)
    (tl : List Bool) (r : Env G) (he : acc = indL tl) (ht : tl.length + 1 <= n) :
    VB W (G := Ty.list Ty.nat :: Ty.bool :: Ty.list Ty.bool :: G)
      (.ite (.var (.s .z)) (appT (zerosT (.var .z)) (.var .z)) (appT (.var .z) (zerosT (.var .z))))
      (Env.cons acc (Env.cons b (Env.cons tl r))) := by
  subst he
  have hW0 : cL 0 (2 ^ n) <= W := Nat.le_trans (cL_mono 0 1 _ _ (Nat.zero_le 1) (Nat.le_refl _)) hW
  have ha : (cV (vcL (vc .nat) (indL tl))).length <= W := ic n W hW tl (Nat.le_of_succ_le ht)
  have hl : (indL tl).length <= 2 ^ n := Nat.le_trans (Nat.le_of_eq (len_ind tl)) (pw_mono (Nat.le_of_succ_le ht))
  have hz := vb_zeros (2 ^ n) W hW0 (G := Ty.list Ty.nat :: Ty.bool :: Ty.list Ty.bool :: G) (.var .z)
    (Env.cons (indL tl) (Env.cons b (Env.cons tl r))) ha hl
  have e := den_zeros (G := Ty.list Ty.nat :: Ty.bool :: Ty.list Ty.bool :: G) (.var .z)
    (Env.cons (indL tl) (Env.cons b (Env.cons tl r)))
  have h1 : VB W (G := Ty.list Ty.nat :: Ty.bool :: Ty.list Ty.bool :: G) (appT (zerosT (.var .z)) (.var .z))
      (Env.cons (indL tl) (Env.cons b (Env.cons tl r))) :=
    vb_app W _ (.var .z) _ hz ha
      (Eq.mpr (congrArg (fun v => (cV (vcL (vc .nat) (List.append v (indL tl)))).length <= W) e) (ic n W hW (true :: tl) ht))
  have h2 : VB W (G := Ty.list Ty.nat :: Ty.bool :: Ty.list Ty.bool :: G) (appT (.var .z) (zerosT (.var .z)))
      (Env.cons (indL tl) (Env.cons b (Env.cons tl r))) :=
    vb_app W (.var .z) _ _ ha hz
      (Eq.mpr (congrArg (fun v => (cV (vcL (vc .nat) (List.append (indL tl) v))).length <= W) e) (ic n W hW (false :: tl) ht))
  cases b with
  | true =>
    have r1 := vb_res W _ _ h1
    exact ⟨r1, bb W h8 true, h1, h2⟩
  | false =>
    have r2 := vb_res W _ _ h2
    exact ⟨r2, bb W h8 false, h1, h2⟩

/-- **value bound for indT.** -/
theorem vb_ind {G : List Ty} (n W : Nat) (h8 : 8 <= W) (hW : cL 1 (2 ^ n) <= W) (q : Tm G (.list .bool)) (r : Env G)
    (hq : VB W q r) (hn : (den q r).length <= n) : VB W (indT q) r := by
  have h2 : 6 * 0 + 2 <= W := Nat.le_trans (Nat.le_add_left 2 6) h8
  refine ⟨?_, hq, ⟨ic n W hW [] (Nat.zero_le n), ⟨nb 1 W h8 1 (Nat.le_refl 1), nb 0 W h2 0 (Nat.le_refl 0)⟩,
    Nat.le_trans (Nat.le_of_eq nil_len) h2⟩, ?_⟩
  · exact Eq.mpr (congrArg (fun v => (cV (vcL (vc .nat) v)).length <= W) (den_ind q r)) (ic n W hW _ hn)
  · exact rec_inv _ (fun u => u.length <= n)
      (fun x tl hq => stepI n W h8 hW _ x tl r ((lrec_congr ([1] : List Nat) _ _ (hsI r) tl).trans (lrec_ind tl)) hq)
      (fun _ _ hq => Nat.le_trans (Nat.le_succ _) hq) _ hn

end Found.Pnp3014

#print axioms Found.Pnp3014.ind_allB
#print axioms Found.Pnp3014.ic
#print axioms Found.Pnp3014.hsI
#print axioms Found.Pnp3014.stepI
#print axioms Found.Pnp3014.vb_ind
