/-
  T330 piece 3172. found/Pnp3172 -- chain 3, step C3-7 s4 (TLA9f-16x, route R2): the value bound of the remainder.
  The start zerosT d has values j zeros (zr_run), so it satisfies the value bound (vb_zerosT). The fold of remT keeps
  the state (remF A ng D tl, (ng, A+1)) (st_remT, from rem_run), whose entries are at most A with length at most D
  (Pnp3169), and each step satisfies the value bound (vb_stepRem). So when p = A + 1, d = D with 1 <= D and D + 1 <= N,
  the coefficients of l and ng are at most A, |ng| <= N, A + A A <= M, A + A <= M, A + 1 < M and W covers the code
  bounds, every value met by remT codes in at most W bits (vb_remT).
    * vb_zerosT, st_remT, vb_remT.
  CIC dependence: none.
-/
import found.Pnp3171
namespace Found.Pnp3172
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3002 (nb)
open Found.Pnp3004 (rec_inv)
open Found.Pnp3005 (allB cL codeL allB_mono)
open Found.Pnp3006 (cP)
open Found.Pnp3116 (zerosN)
open Found.Pnp3120 (remF)
open Found.Pnp3124 (SR GR zerosT zr_run den_zerosT stepR remT rem_run)
open Found.Pnp3159 (le3)
open Found.Pnp3161 (prodLN)
open Found.Pnp3169 (allB_zerosN len_zerosN allB_remF len_remF)
open Found.Pnp3171 (cS codeSR vb_stepRem)

section
variable {G : List Ty}

/-- **the start of the remainder satisfies the value bound.** -/
theorem vb_zerosT (A M N W D : Nat) (hM : 6 * M + 2 <= W) (hAM : A <= M) (hL : cL M N <= W) (hDN : D <= N)
    (d : Tm G .nat) (r : Env G) (hd : VB W d r) (hD : den d r = D) : VB W (zerosT d) r := by
  have hcl : forall l : List Nat, allB A l -> l.length <= N -> (cV (vc (.list .nat) l)).length <= W := fun l hl hn =>
    Nat.le_trans (codeL M N l (allB_mono A M hAM l hl) hn) hL
  refine ⟨?_, hd, hcl [] True.intro (Nat.zero_le N), fun j hj => ⟨?_, nb M W hM 0 (Nat.zero_le M), ?_⟩⟩
  · show (cV (vc (.list .nat) (nrec ([] : List Nat) (fun _ s => (0 : Nat) :: s) (den d r)))).length <= W
    refine Eq.mpr (congrArg (fun L : List Nat => (cV (vc (.list .nat) L)).length <= W) (zr_run A (den d r))) ?_
    exact hcl _ (allB_zerosN A _) (Nat.le_trans (Nat.le_of_eq (len_zerosN A _)) (Nat.le_trans (Nat.le_of_eq hD) hDN))
  · show (cV (vc (.list .nat) (((0 : Nat) :: nrec ([] : List Nat) (fun _ s => (0 : Nat) :: s) j : List Nat)))).length <= W
    refine Eq.mpr (congrArg (fun L : List Nat => (cV (vc (.list .nat) ((0 : Nat) :: L))).length <= W) (zr_run A j)) ?_
    have hjD : Nat.succ j <= D := Eq.mpr (congrArg (fun x => Nat.lt j x) hD.symm) hj
    exact hcl _ ⟨Nat.zero_le A, allB_zerosN A j⟩
      (Nat.le_trans (Nat.le_of_eq (congrArg Nat.succ (len_zerosN A j))) (Nat.le_trans hjD hDN))
  · show (cV (vc (.list .nat) (nrec ([] : List Nat) (fun _ s => (0 : Nat) :: s) j))).length <= W
    refine Eq.mpr (congrArg (fun L : List Nat => (cV (vc (.list .nat) L)).length <= W) (zr_run A j)) ?_
    have hjD : Nat.succ j <= D := Eq.mpr (congrArg (fun x => Nat.lt j x) hD.symm) hj
    exact hcl _ (allB_zerosN A j) (Nat.le_trans (Nat.le_of_eq (len_zerosN A j)) (Nat.le_trans (Nat.le_succ j) (Nat.le_trans hjD hDN)))

theorem st_remT (A D : Nat) (ng : Tm G (.list .nat)) (p d : Tm G .nat) (r : Env G) (hp : den p r = A + 1) (hD : den d r = D)
    (tl : List Nat) :
    lrec (den (G := G) (.pair (zerosT d) (.pair ng p)) r) (fun c tl s => den (G := GR G) stepR
      (.cons (t := SR) s (.cons (t := .nat) c (.cons (t := .list .nat) tl r)))) tl = ((remF A (den ng r) D tl, (den ng r, A + 1)) : Ty.D SR) := by
  have ez : den (G := G) (.pair (zerosT d) (.pair ng p)) r = ((zerosN A D, (den ng r, A + 1)) : Ty.D SR) := by
    show ((den (zerosT d) r, (den ng r, den p r)) : Ty.D SR) = _
    rw [den_zerosT A d r, hD, hp]
  rw [ez]
  exact rem_run r A (A + 1) rfl (den ng r) D tl

/-- **the value bound of the remainder.** -/
theorem vb_remT (A M N W D : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hP : cP M N <= W) (hS : cS M N <= W)
    (hAA : A + A * A <= M) (hA2 : A + A <= M) (hA1 : Nat.lt (A + 1) M) (h1 : 1 <= D) (hDN : D + 1 <= N)
    (l ng : Tm G (.list .nat)) (p d : Tm G .nat) (r : Env G)
    (hl : VB W l r) (hng : VB W ng r) (hpv : VB W p r) (hdv : VB W d r)
    (hp : den p r = A + 1) (hD : den d r = D)
    (hlB : allB A (den l r)) (hlN : (den l r).length <= N) (hgB : allB A (den ng r)) (hgN : (den ng r).length <= N) :
    VB W (remT l ng p d) r := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have hAM : A <= M := Nat.le_trans (Nat.le_add_right A (A * A)) hAA
  have hP1M : A + 1 <= M := Nat.le_of_lt hA1
  have hDN' : D <= N := Nat.le_trans (Nat.le_succ D) hDN
  have hLW : cL M N <= W := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hW))
  have hcl : forall u : List Nat, allB A u -> u.length <= N -> (cV (vc (.list .nat) u)).length <= W := fun u hu hn =>
    Nat.le_trans (codeL M N u (allB_mono A M hAM u hu) hn) hLW
  have hstc : forall u : List Nat, allB A u -> u.length <= N ->
      (cV (vc SR ((u, (den ng r, A + 1)) : Ty.D SR))).length <= W := fun u hu hn =>
    Nat.le_trans (codeSR M N u (den ng r) (A + 1) (allB_mono A M hAM u hu) hn (allB_mono A M hAM _ hgB) hgN hP1M) hS
  have hst := st_remT A D ng p d r hp hD
  have hfin := hst (den l r)
  have hRB := allB_remF A (den ng r) D (den l r)
  have hRN : (remF A (den ng r) D (den l r)).length <= N := Nat.le_trans (len_remF A (den ng r) D h1 (den l r)) hDN'
  have hpr : (cV (vc (.prod (.list .nat) .nat) ((den ng r, den p r) : Ty.D (.prod (.list .nat) .nat)))).length <= W :=
    Nat.le_trans (Eq.mpr (congrArg (fun x : Nat => (cV (vc (.prod (.list .nat) .nat) ((den ng r, x) : Ty.D (.prod (.list .nat) .nat)))).length
      <= cL M N + cL M N + 2 + (6 * M + 2)) hp) (prodLN M N (den ng r) (A + 1) (allB_mono A M hAM _ hgB) hgN hP1M)) hW
  have hz0 : VB W (zerosT d) r := vb_zerosT A M N W D hM hAM hLW hDN' d r hdv hD
  have hs0 : (cV (vc SR (den (G := G) (.pair (zerosT d) (.pair ng p)) r))).length <= W := by
    show (cV (vc SR ((den (zerosT d) r, (den ng r, den p r)) : Ty.D SR))).length <= W
    rw [den_zerosT A d r, hD, hp]
    exact hstc _ (allB_zerosN A D) (Nat.le_trans (Nat.le_of_eq (len_zerosN A D)) hDN')
  refine ⟨?_, ⟨?_, hl, ⟨hs0, hz0, ⟨hpr, hng, hpv⟩⟩, ?_⟩⟩
  · show (cV (vc (.list .nat) (lrec (den (G := G) (.pair (zerosT d) (.pair ng p)) r) (fun c tl s => den (G := GR G) stepR
      (.cons (t := SR) s (.cons (t := .nat) c (.cons (t := .list .nat) tl r)))) (den l r)).1)).length <= W
    rw [hfin]
    exact hcl _ hRB hRN
  · show (cV (vc SR (lrec (den (G := G) (.pair (zerosT d) (.pair ng p)) r) (fun c tl s => den (G := GR G) stepR
      (.cons (t := SR) s (.cons (t := .nat) c (.cons (t := .list .nat) tl r)))) (den l r)))).length <= W
    rw [hfin]
    exact hstc _ hRB hRN
  · refine rec_inv _ (fun u => allB A u /\ u.length <= N) (fun x tl hq => ?_)
      (fun _ _ hq => ⟨hq.1.2, Nat.le_trans (Nat.le_succ _) hq.2⟩) (den l r) ⟨hlB, hlN⟩
    rw [hst tl]
    exact vb_stepRem A M N W D h8 h3 hW hP hS hAA hA2 hA1 h1 hDN _ (den ng r) x tl r (allB_remF A _ D tl)
      (len_remF A _ D h1 tl) hgB hgN hq.1.1

end

end Found.Pnp3172

#print axioms Found.Pnp3172.vb_zerosT
#print axioms Found.Pnp3172.st_remT
#print axioms Found.Pnp3172.vb_remT
