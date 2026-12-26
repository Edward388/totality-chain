/-
  T330 piece 3012. found/Pnp3012 -- cell 3, step C3-7 (s3, TL6o): value bounds for zerosT and zlT.
  zerosT l (zeros of the same length) satisfies VB W when W covers the code of N zeros, cL 0 N, and |l| <= N (vb_zeros).
  zlT k (2^K zeros, K = den k) satisfies VB W when cL 0 (2^K) <= W (vb_zl); every accumulator of its natrec is zl j
  with j <= K (nrec_zl), whose length 2^j is at most 2^K (pw_mono).
    * zeros_allB, zeros_len, zc, consZ, vb_zeros, zl_allB, pw_mono, zlc, step_zl, nrec_zl, vb_zl.
  CIC dependence: none.
-/
import found.Pnp3011
import found.Pnp2996
namespace Found.Pnp3012
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (appT den_app)
open Found.Pnp2995 (zl zerosOf len_zl pow_succ2)
open Found.Pnp2996 (zerosT zlT lrec_zeros den_zeros den_zl)
open Found.Pnp2999 (nil_len)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3003 (vb_app)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL codeL allB_app)

theorem zeros_allB : forall u : List Nat, allB 0 (zerosOf u)
  | [] => True.intro
  | _ :: u => ⟨Nat.le_refl 0, zeros_allB u⟩

theorem zeros_len : forall u : List Nat, (zerosOf u).length = u.length
  | [] => rfl
  | _ :: u => congrArg Nat.succ (zeros_len u)

theorem zc (N W : Nat) (hW : cL 0 N <= W) (u : List Nat) (hu : u.length <= N) :
    (cV (vcL (vc .nat) (zerosOf u))).length <= W :=
  Nat.le_trans (codeL 0 N _ (zeros_allB u) (Nat.le_trans (Nat.le_of_eq (zeros_len u)) hu)) hW

theorem consZ {G : List Ty} (W : Nat) (acc : List Nat) (x : Nat) (tl : List Nat) (r : Env G)
    (h0 : (cV (vcN 0)).length <= W) (hacc : (cV (vcL (vc .nat) acc)).length <= W)
    (hc : (cV (vcL (vc .nat) ((0 : Nat) :: acc))).length <= W) :
    VB W (G := Ty.list Ty.nat :: Ty.nat :: Ty.list Ty.nat :: G) (.cons .zero (.var .z))
      (Env.cons (t := Ty.list Ty.nat) acc (Env.cons (t := Ty.nat) x (Env.cons (t := Ty.list Ty.nat) tl r))) :=
  ⟨hc, h0, hacc⟩

/-- **value bound for zerosT.** -/
theorem vb_zeros {G : List Ty} (N W : Nat) (hW : cL 0 N <= W) (l : Tm G (.list .nat)) (r : Env G) (hl : VB W l r)
    (hn : (den l r).length <= N) : VB W (zerosT l) r := by
  have h2 : 6 * 0 + 2 <= W := Nat.le_trans (Nat.le_add_left 2 _) hW
  have h0 : (cV (vcN 0)).length <= W := nb 0 W h2 0 (Nat.le_refl 0)
  refine ⟨?_, hl, Nat.le_trans (Nat.le_of_eq nil_len) h2, ?_⟩
  · exact Eq.mpr (congrArg (fun v => (cV (vcL (vc .nat) v)).length <= W) (den_zeros l r)) (zc N W hW _ hn)
  · refine rec_inv _ (fun u => u.length <= N) (fun x tl hq => ?_) (fun _ _ hq => Nat.le_trans (Nat.le_succ _) hq) _ hn
    have ht : tl.length <= N := Nat.le_trans (Nat.le_succ _) hq
    exact consZ W _ x tl r h0
      (Eq.mpr (congrArg (fun v => (cV (vcL (vc .nat) v)).length <= W) (lrec_zeros tl)) (zc N W hW tl ht))
      (Eq.mpr (congrArg (fun v => (cV (vcL (vc .nat) ((0 : Nat) :: v))).length <= W) (lrec_zeros tl)) (zc N W hW (x :: tl) hq))

theorem zl_allB : forall j : Nat, allB 0 (zl j)
  | 0 => ⟨Nat.le_refl 0, True.intro⟩
  | j + 1 => allB_app 0 _ _ (zl_allB j) (zl_allB j)

theorem pw_mono {j K : Nat} (h : j <= K) : 2 ^ j <= 2 ^ K := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (pow_succ2 _).symm))

theorem zlc (j K W : Nat) (hj : j <= K) (hW : cL 0 (2 ^ K) <= W) : (cV (vcL (vc .nat) (zl j))).length <= W :=
  Nat.le_trans (codeL 0 (2 ^ K) _ (zl_allB j) (Nat.le_trans (Nat.le_of_eq (len_zl j)) (pw_mono hj))) hW

theorem step_zl {G : List Ty} (r : Env G) (acc : List Nat) (i : Nat) :
    den (G := Ty.list Ty.nat :: Ty.nat :: G) (appT (.var .z) (.var .z)) (Env.cons (t := Ty.list Ty.nat) acc (Env.cons (t := Ty.nat) i r))
      = List.append acc acc := den_app _ _ _

theorem nrec_zl {G : List Ty} (r : Env G) : forall j : Nat,
    nrec ([0] : List Nat) (fun i acc => den (G := Ty.list Ty.nat :: Ty.nat :: G) (appT (.var .z) (.var .z))
      (Env.cons (t := Ty.list Ty.nat) acc (Env.cons (t := Ty.nat) i r))) j = zl j
  | 0 => rfl
  | j + 1 => (step_zl r _ j).trans (congrArg (fun v => List.append v v) (nrec_zl r j))

/-- **value bound for zlT.** -/
theorem vb_zl {G : List Ty} (K W : Nat) (hW : cL 0 (2 ^ K) <= W) (k : Tm G .nat) (r : Env G) (hk : den k r = K)
    (hkV : VB W k r) : VB W (zlT k) r := by
  have h2 : 6 * 0 + 2 <= W := Nat.le_trans (Nat.le_add_left 2 _) hW
  have h0 : (cV (vcN 0)).length <= W := nb 0 W h2 0 (Nat.le_refl 0)
  refine ⟨?_, hkV, ⟨zlc 0 K W (Nat.zero_le K) hW, h0, Nat.le_trans (Nat.le_of_eq nil_len) h2⟩, fun j hj => ?_⟩
  · exact Eq.mpr (congrArg (fun v => (cV (vcL (vc .nat) v)).length <= W) ((den_zl k r).trans (congrArg zl hk)))
      (zlc K K W (Nat.le_refl K) hW)
  · have hjK : j + 1 <= K := Nat.le_trans hj (Nat.le_of_eq hk)
    have hacc : (cV (vcL (vc .nat) (nrec ([0] : List Nat) (fun i acc => den (G := Ty.list Ty.nat :: Ty.nat :: G) (appT (.var .z) (.var .z))
        (Env.cons (t := Ty.list Ty.nat) acc (Env.cons (t := Ty.nat) i r))) j))).length <= W :=
      Eq.mpr (congrArg (fun v => (cV (vcL (vc .nat) v)).length <= W) (nrec_zl r j)) (zlc j K W (Nat.le_of_succ_le hjK) hW)
    exact vb_app W (.var .z) (.var .z) _ hacc hacc
      (Eq.mpr (congrArg (fun v => (cV (vcL (vc .nat) (List.append v v))).length <= W) (nrec_zl r j)) (zlc (j + 1) K W hjK hW))

end Found.Pnp3012

#print axioms Found.Pnp3012.zeros_allB
#print axioms Found.Pnp3012.zeros_len
#print axioms Found.Pnp3012.zc
#print axioms Found.Pnp3012.consZ
#print axioms Found.Pnp3012.vb_zeros
#print axioms Found.Pnp3012.zl_allB
#print axioms Found.Pnp3012.pw_mono
#print axioms Found.Pnp3012.zlc
#print axioms Found.Pnp3012.step_zl
#print axioms Found.Pnp3012.nrec_zl
#print axioms Found.Pnp3012.vb_zl
