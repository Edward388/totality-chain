/-
  T330 piece 3445. found/Pnp3445 -- chain 3, step 18t-11h-20x(c5d-1): the value bound of a constant table.
  The code of a list bounds the code of its head, and the code of a pair bounds the codes of both parts
  (code_head; the facts on pairs and on enc are Pnp3404.cl, Pnp3404.cr and Pnp983.le_enc). So a constant list of pairs litP l, and a constant table
  litL L, has value bound W as soon as the code of l, resp. L, is at most W (vb_litP, vb_litL). Row 0 of the
  certificate table litL (facL fac 0 (M + 1)) of the slot compiler is fac 0 (row0_fac); so it is empty when fac 0 is.
    * code_head, vb_litP, vb_litL, row0_fac.
  CIC dependence: none.
-/
import found.Pnp3443
import found.Pnp3338
import found.Pnp3405
import found.Pnp3154
import found.Pnp983
import found.Pnp3155
namespace Found.Pnp3445
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp4 (enc)
open Found.Pnp3046 (numT den_numT)
open Found.Pnp3310 (nthG)
open Found.Pnp3338 (litP litL facL den_litP den_litL)

theorem code_head (t : Ty) (x : Ty.D t) (l : List (Ty.D t)) :
    (cV (vc t x)).length <= (cV (vc (.list t) (x :: l))).length :=
  Found.Pnp983.le_enc (cV (vc t x)) (cV (vcL (vc t) l))

variable {G : List Ty}

/-- **the value bound of a constant list of pairs.** -/
theorem vb_litP (W : Nat) (r : Env G) : forall l : List (Nat × Nat),
    (cV (vc (.list (.prod .nat .nat)) l)).length <= W -> VB W (litP (G := G) l) r
  | [], h => h
  | (a, b) :: l, h => by
    have hp : (cV (vc (.prod .nat .nat) (a, b))).length <= W :=
      Nat.le_trans (code_head (.prod .nat .nat) (a, b) l) h
    have ht : (cV (vc (.list (.prod .nat .nat)) l)).length <= W :=
      Nat.le_trans (Found.Pnp3154.code_tail (.prod .nat .nat) (a, b) l) h
    have ha : 6 * a + 2 <= W :=
      Nat.le_trans (Nat.le_of_eq (Found.Pnp2999.cvN_len a).symm) (Nat.le_trans (Found.Pnp3404.cl (a := .nat) (b := .nat) (a, b)) hp)
    have hb : 6 * b + 2 <= W :=
      Nat.le_trans (Nat.le_of_eq (Found.Pnp2999.cvN_len b).symm) (Nat.le_trans (Found.Pnp3404.cr (a := .nat) (b := .nat) (a, b)) hp)
    have e1 : den (litP (G := G) ((a, b) :: l)) r = (a, b) :: l := den_litP r ((a, b) :: l)
    have e2 : den (Tm.pair (numT (H := G) a) (numT (H := G) b)) r = (a, b) := by
      show (den (numT (H := G) a) r, den (numT (H := G) b) r) = (a, b)
      rw [den_numT, den_numT]
      rfl
    refine ⟨?_, ⟨?_, Found.Pnp3405.vb_numT W r a ha, Found.Pnp3405.vb_numT W r b hb⟩, vb_litP W r l ht⟩
    · show (cV (vc (.list (.prod .nat .nat)) (den (litP (G := G) ((a, b) :: l)) r))).length <= W
      rw [e1]
      exact h
    · show (cV (vc (.prod .nat .nat) (den (Tm.pair (numT (H := G) a) (numT (H := G) b)) r))).length <= W
      rw [e2]
      exact hp

/-- **the value bound of a constant table.** -/
theorem vb_litL (W : Nat) (r : Env G) : forall L : List (List (Nat × Nat)),
    (cV (vc (.list (.list (.prod .nat .nat))) L)).length <= W -> VB W (litL (G := G) L) r
  | [], h => h
  | l :: L, h => by
    have hl : (cV (vc (.list (.prod .nat .nat)) l)).length <= W :=
      Nat.le_trans (code_head (.list (.prod .nat .nat)) l L) h
    have ht : (cV (vc (.list (.list (.prod .nat .nat))) L)).length <= W :=
      Nat.le_trans (Found.Pnp3154.code_tail (.list (.prod .nat .nat)) l L) h
    have e1 : den (litL (G := G) (l :: L)) r = l :: L := den_litL r (l :: L)
    refine ⟨?_, vb_litP W r l hl, vb_litL W r L ht⟩
    show (cV (vc (.list (.list (.prod .nat .nat))) (den (litL (G := G) (l :: L)) r))).length <= W
    rw [e1]
    exact h

/-- **row 0 of the certificate table.** -/
theorem row0_fac (fac : Nat -> List (Nat × Nat)) (M : Nat) (r : Env G) :
    nthG [] (den (litL (G := G) (facL fac 0 (M + 1))) r) 0 = fac 0 :=
  congrArg (fun L => nthG [] L 0) (den_litL r (facL fac 0 (M + 1)))

end Found.Pnp3445

#print axioms Found.Pnp3445.code_head
#print axioms Found.Pnp3445.vb_litP
#print axioms Found.Pnp3445.vb_litL
#print axioms Found.Pnp3445.row0_fac
