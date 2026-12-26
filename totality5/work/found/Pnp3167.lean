/-
  T330 piece 3167. found/Pnp3167 -- chain 3, step C3-7 s4 (TLA9f-16u, route R2): the value bound of multiplication by
  x in F_p[x]/(g). Sums of entries bounded by Ma and Mb are bounded by Ma + Mb (allB_zipS) and zipS is not longer than
  its first list (len_zipS); products of entries bounded by A are bounded by A A (allB_mulA). So when a and ng have
  entries at most A with A + A A <= M, 0 < p < M, |a| + 1 <= N, |ng| <= N and W covers the code bounds, every value met
  by xmulPT codes in at most W bits (vb_xmulPT).
    * allB_mem, allB_zipS, len_zipS, allB_mulA, vb_xmulPT.
  CIC dependence: none.
-/
import found.Pnp3165
import found.Pnp3163
import found.Pnp3006
namespace Found.Pnp3167
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (zipS)
open Found.Pnp2992 (zipT den_zip)
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP vb_zip)
open Found.Pnp3057 (scalT mulL len_mulL den_scalT)
open Found.Pnp3059 (lastS initS lastT initT xmulPT den_lastT den_initT)
open Found.Pnp3159 (le3)
open Found.Pnp3161 (vb_mapMT)
open Found.Pnp3163 (vb_scalT allB_mulL)
open Found.Pnp3165 (vb_lastT vb_initT last_le allB_initS len_initS)

theorem allB_mem (A : Nat) : forall (l : List Nat), allB A l -> forall x, List.Mem x l -> x <= A
  | _ :: _, h, _, .head _ => h.1
  | _ :: l, h, x, .tail _ hx => allB_mem A l h.2 x hx

theorem allB_zipS (Ma Mb : Nat) : forall (a b : List Nat), allB Ma a -> allB Mb b -> allB (Ma + Mb) (zipS a b)
  | [], _, _, _ => True.intro
  | _ :: _, [], _, _ => True.intro
  | _ :: a, _ :: b, ha, hb => ⟨Nat.add_le_add ha.1 hb.1, allB_zipS Ma Mb a b ha.2 hb.2⟩

theorem len_zipS : forall (a b : List Nat), (zipS a b).length <= a.length
  | [], _ => Nat.le_refl 0
  | _ :: _, [] => Nat.zero_le _
  | _ :: a, _ :: b => Nat.succ_le_succ (len_zipS a b)

theorem allB_mulA (A c : Nat) (hc : c <= A) (l : List Nat) (hl : allB A l) : allB (A * A) (mulL c l) :=
  allB_mulL (A * A) c l (fun x hx => Nat.mul_le_mul (allB_mem A l hl x hx) hc)

section
variable {G : List Ty}

/-- **the value bound of multiplication by x mod (p, g).** -/
theorem vb_xmulPT (A M N W : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hAA : A + A * A <= M)
    (a ng : Tm G (.list .nat)) (p : Tm G .nat) (r : Env G) (ha : VB W a r) (hng : VB W ng r) (hp : VB W p r)
    (hP0 : Nat.lt 0 (den p r)) (hP1 : Nat.lt (den p r) M)
    (haB : allB A (den a r)) (hngB : allB A (den ng r)) (haN : (den a r).length + 1 <= N) (hngN : (den ng r).length <= N) :
    VB W (xmulPT a ng p) r := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hAM : A <= M := Nat.le_trans (Nat.le_add_right A (A * A)) hAA
  have hAAM : A * A <= M := Nat.le_trans (Nat.le_add_left (A * A) A) hAA
  have hcl : forall l : List Nat, allB M l -> l.length <= N -> (cV (vc (.list .nat) l)).length <= W := fun l hl hn =>
    Nat.le_trans (codeL M N l hl hn) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) hW)))
  have hlast : lastS (den a r) <= A := last_le A (den a r) haB
  have hI : allB A (0 :: initS (den a r)) := ⟨Nat.zero_le A, allB_initS A (den a r) haB⟩
  have hIn : (0 :: initS (den a r)).length <= N := Nat.le_trans (Nat.succ_le_succ (len_initS (den a r))) haN
  have hng' : (den ng r).length <= N := hngN
  have hL : VB W (G := G) (.cons .zero (initT a)) r := by
    refine ⟨?_, nb M W hM 0 (Nat.zero_le M), vb_initT W a r ha⟩
    show (cV (vc (.list .nat) ((0 : Nat) :: den (initT a) r))).length <= W
    rw [den_initT]
    exact hcl _ (allB_mono A M hAM _ hI) hIn
  have hS : VB W (scalT ng (lastT a)) r :=
    vb_scalT M N W h3 hW ng (lastT a) r hng (vb_lastT W a r (nb M W hM 0 (Nat.zero_le M)) ha)
      (Eq.mpr (congrArg (fun c : Nat => Nat.le c M) (den_lastT a r)) (Nat.le_trans hlast hAM))
      (allB_mono A M hAM _ hngB)
      (fun x hx => Eq.mpr (congrArg (fun c : Nat => Nat.mul x c <= M) (den_lastT a r))
        (Nat.le_trans (Nat.mul_le_mul (allB_mem A _ hngB x hx) hlast) hAAM)) hngN
  have eL : den (G := G) (.cons .zero (initT a)) r = ((0 : Nat) :: initS (den a r) : List Nat) :=
    congrArg (List.cons (0 : Nat)) (den_initT a r)
  have eS : den (scalT ng (lastT a)) r = mulL (lastS (den a r)) (den ng r) :=
    (den_scalT ng (lastT a) r).trans (congrArg (fun c => mulL c (den ng r)) (den_lastT a r))
  have hSB : allB (A * A) (den (scalT ng (lastT a)) r) := eS ▸ allB_mulA A _ hlast _ hngB
  have hSN : (den (scalT ng (lastT a)) r).length <= N :=
    Nat.le_trans (Nat.le_of_eq (congrArg List.length eS)) (Nat.le_trans (Nat.le_of_eq (len_mulL _ _)) hngN)
  have hZ := vb_zip A (A * A) M N W hAA hAAM hP hM (.cons .zero (initT a)) (scalT ng (lastT a)) r hL hS
    (eL ▸ hI) hSB (eL ▸ hIn) hSN
  have eZ := den_zip (G := G) (.cons .zero (initT a)) (scalT ng (lastT a)) r
  exact vb_mapMT M N W h8 h3 hW _ p r hZ hp hP0 hP1
    (eZ ▸ allB_zipS A (A * A) _ _ (eL ▸ hI) hSB |> allB_mono (A + A * A) M hAA _)
    (Nat.le_trans (Nat.le_of_eq (congrArg List.length eZ)) (Nat.le_trans (len_zipS _ _) (eL ▸ hIn)))

end

end Found.Pnp3167

#print axioms Found.Pnp3167.allB_mem
#print axioms Found.Pnp3167.allB_zipS
#print axioms Found.Pnp3167.len_zipS
#print axioms Found.Pnp3167.allB_mulA
#print axioms Found.Pnp3167.vb_xmulPT
