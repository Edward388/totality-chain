/-
  T330 piece 3481. found/Pnp3481 -- chain 3, step 18t-11h-20x(c5d-9): the value bound of the layer modulus term.
  kAtT R ps kd l (Pnp3302) reads l by natcase: layer 0 gives kd; layer i + 1 computes j = i mod (R + 1) with modT,
  compares j < R and returns the j-th entry of ps (nthNT, which is the indexing term nthGT with default 0) or kd. With
  R + 2 <= M, l <= M and 3 (6M + 2) + 2 <= W every value is bounded: the counter i and the residue are below M, the
  modulus R + 1 is below M (Pnp3159 vb_modT), the comparison is bounded by Pnp3002 vb_blt, the indexing by Pnp3409
  vb_nthGT, and the result is either kd or the indexed entry, both of code at most W (vb_kAtT).
    * md_lt, ite_code, vb_kAtT.
  CIC dependence: none.
-/
import found.Pnp3302
import found.Pnp3159
import found.Pnp3409
import found.Pnp3011
namespace Found.Pnp3481
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2986 (bltT)
open Found.Pnp2987 (ren wk1 den_wk1 agree_wk1)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3002 (nb)
open Found.Pnp3046 (nthNT)
open Found.Pnp3053 (den_modT)
open LibMod (md)
open Found.Pnp3302 (kAtT)

theorem md_lt (p a : Nat) (hp : 0 < p) : md p a < p :=
  (Found.Pnp3053.cnt_md p hp a) ▸ (Found.Pnp3053.cnt_inv p hp a).1

variable {G : List Ty}

/-- the code of a conditional value is at most W when both branches are. -/
theorem ite_code {t : Ty} (W : Nat) (c : Tm G .bool) (x y : Tm G t) (r : Env G)
    (hx : (cV (vc t (den x r))).length <= W) (hy : (cV (vc t (den y r))).length <= W) :
    (cV (vc t (den (.ite c x y) r))).length <= W := by
  show (cV (vc t (bite (den x r) (den y r) (den c r)))).length <= W
  cases den c r
  · exact hy
  · exact hx

/-- **the value bound of the layer modulus term.** -/
theorem vb_kAtT (W M : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (R : Tm G .nat) (ps : Tm G (.list .nat)) (kd l : Tm G .nat) (r : Env G)
    (hR : VB W R r) (hps : VB W ps r) (hkd : VB W kd r) (hl : VB W l r)
    (hRM : Nat.le (Nat.add (den R r) 2) M) (hlM : Nat.le (den l r) M) : VB W (kAtT R ps kd l) r := by
  have hM : 6 * M + 2 <= W := Found.Pnp3159.le3 (6 * M + 2) W h3
  have vS : forall i : Nat, Nat.succ i = den l r ->
      VB W (Tm.ite (bltT (Found.Pnp3053.modT (Tm.var (G := .nat :: G) .z) (.succ (ren R (wk1 .nat)))) (ren R (wk1 .nat)))
        (nthNT (ren ps (wk1 .nat)) (Found.Pnp3053.modT (Tm.var (G := .nat :: G) .z) (.succ (ren R (wk1 .nat)))))
        (ren kd (wk1 .nat))) (Env.cons (t := .nat) i r) := by
    intro i hi
    have iM : i <= M := Nat.le_trans (Nat.le_succ i) (hi ▸ hlM)
    have vi : VB W (Tm.var (G := .nat :: G) .z) (Env.cons (t := .nat) i r) := nb M W hM i iM
    have vR : VB W (ren R (wk1 .nat)) (Env.cons (t := .nat) i r) :=
      Found.Pnp3011.vb_ren W R (wk1 .nat) r _ (agree_wk1 .nat r i) hR
    have dR : den (ren R (wk1 .nat)) (Env.cons (t := .nat) i r) = den R r := den_wk1 .nat R r i
    have R1M : Nat.le (Nat.add (den R r) 1) M := Nat.le_of_succ_le hRM
    have vR1 : VB W (Tm.succ (ren R (wk1 .nat))) (Env.cons (t := .nat) i r) := by
      refine ⟨?_, vR⟩
      show (cV (vcN (Nat.succ (den (ren R (wk1 .nat)) (Env.cons (t := .nat) i r))))).length <= W
      rw [dR]; exact nb M W hM _ R1M
    have p0 : Nat.lt 0 (den (Tm.succ (ren R (wk1 .nat))) (Env.cons (t := .nat) i r)) := Nat.succ_pos _
    have pM : Nat.lt (den (Tm.succ (ren R (wk1 .nat))) (Env.cons (t := .nat) i r)) M := by
      show Nat.succ (den (ren R (wk1 .nat)) (Env.cons (t := .nat) i r)) < M
      rw [dR]; exact hRM
    have vm := Found.Pnp3159.vb_modT M W h8 h3 _ _ _ vi vR1 p0 pM
    have dm : den (Found.Pnp3053.modT (Tm.var (G := .nat :: G) .z) (.succ (ren R (wk1 .nat)))) (Env.cons (t := .nat) i r) =
        md (Nat.add (den R r) 1) i := by
      rw [den_modT _ _ _ p0]
      show md (Nat.succ (den (ren R (wk1 .nat)) (Env.cons (t := .nat) i r))) i = _
      rw [dR]
    have mM : Nat.le (Nat.succ (den (Found.Pnp3053.modT (Tm.var (G := .nat :: G) .z) (.succ (ren R (wk1 .nat)))) (Env.cons (t := .nat) i r))) M := by
      rw [dm]; exact Nat.le_trans (md_lt (Nat.add (den R r) 1) i (Nat.succ_pos _)) R1M
    have vc0 := Found.Pnp3002.vb_blt M W h8 hM _ _ _ vm vR mM
    have v0 : VB W (Tm.zero (G := .nat :: G)) (Env.cons (t := .nat) i r) :=
      Nat.le_trans (Nat.le_succ 2) (Nat.le_trans (Nat.le_add_left 3 5) h8)
    have vP : VB W (ren ps (wk1 .nat)) (Env.cons (t := .nat) i r) :=
      Found.Pnp3011.vb_ren W ps (wk1 .nat) r _ (agree_wk1 .nat r i) hps
    have vN : VB W (nthNT (ren ps (wk1 .nat)) (Found.Pnp3053.modT (Tm.var (G := .nat :: G) .z) (.succ (ren R (wk1 .nat)))))
        (Env.cons (t := .nat) i r) := Found.Pnp3409.vb_nthGT W _ _ _ _ v0 vP vm
    have vK : VB W (ren kd (wk1 .nat)) (Env.cons (t := .nat) i r) :=
      Found.Pnp3011.vb_ren W kd (wk1 .nat) r _ (agree_wk1 .nat r i) hkd
    exact ⟨ite_code W _ _ _ _ (vb_res W _ _ vN) (vb_res W _ _ vK), vc0, vN, vK⟩
  refine ⟨?_, hl, hkd, vS⟩
  show (cV (vc .nat (ncase (den kd r) (fun i => den (Tm.ite (bltT (Found.Pnp3053.modT (Tm.var (G := .nat :: G) .z) (.succ (ren R (wk1 .nat)))) (ren R (wk1 .nat)))
        (nthNT (ren ps (wk1 .nat)) (Found.Pnp3053.modT (Tm.var (G := .nat :: G) .z) (.succ (ren R (wk1 .nat)))))
        (ren kd (wk1 .nat))) (Env.cons (t := .nat) i r)) (den l r)))).length <= W
  generalize hL : den l r = L at vS
  cases L with
  | zero => exact vb_res W kd r hkd
  | succ i => exact vb_res W _ _ (vS i rfl)

end Found.Pnp3481

#print axioms Found.Pnp3481.md_lt
#print axioms Found.Pnp3481.ite_code
#print axioms Found.Pnp3481.vb_kAtT
