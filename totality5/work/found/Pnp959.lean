/-
  T330 piece 959. found/Pnp959 -- running the circuit machine is computed (route (a)-3, CVP in
  P_RM, step 12: the loop of Owf229 iterates NX of Pnp953 from the start state; the state stays
  packed and its length stays below a polynomial, by Pnp956).

  st0 c is the start state (mode gp, value false, code c, empty frame and wire strings). For input
  maps X (input bits) and C0 (code) computed on R with |X z|, |C0 z| at most |z|, and a computed
  step count jl z at most pe J |z|, the map z |-> iterL NX (jl z) (encZ (X z) (st0 (C0 z))) is
  computed on R (cf_run), and its value is the packed result of itN (run_val).
    * st0, bndB; traj_len, cf_run, run_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp956
import found.Owf229

namespace Found.Pnp959

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF)
open Found.Owf229 (cf_iterG)
open Found.Pnp271 (cf_const)
open Found.Pnp932 (T4 itN)
open Found.Pnp938 (encZ ZP cf_pack)
open Found.Pnp953 (NX it_val cf_NX)
open Found.Pnp956 (szT it_sz len_encZ)

def st0 (c : List Bool) : T4 := ([true, false, false], c, [], [])

def bndB (J : PE) : PE := .add (.mul (.c 4) .x) (.add (.mul (.c 8) J) (.c 16))

theorem traj_len (xl c : List Bool) (n i pj : Nat) (ha : xl.length <= n) (hc : c.length <= n) (hi : i <= pj) :
    (encZ xl (itN xl i (st0 c))).length <= 4 * n + (8 * pj + 16) := by
  rw [len_encZ]
  have s1 := it_sz xl i (st0 c)
  have s0 : szT (st0 c) = 3 + c.length := by
    show 3 + c.length + 0 + 0 = 3 + c.length
    rfl
  rw [s0] at s1
  have s2 : szT (itN xl i (st0 c)) <= 3 + n + 4 * pj :=
    Nat.le_trans s1 (Nat.add_le_add (Nat.add_le_add_left hc 3) (Nat.mul_le_mul_left 4 hi))
  have s3 := Nat.add_le_add (Nat.add_le_add ha ha) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 s2) 10)
  have e : n + n + (2 * (3 + n + 4 * pj) + 10) = 4 * n + (8 * pj + 16) := by lib_nat
  rw [e] at s3; exact s3

theorem cf_run (R : List Bool -> Prop) (X C0 : List Bool -> List Bool) (jl : List Bool -> Nat) (J : PE)
    (cX : CompF R X) (cC : CompF R C0) (cj : CompF R (fun z => tr (jl z)))
    (hX : forall z, R z -> (X z).length <= z.length) (hC : forall z, R z -> (C0 z).length <= z.length)
    (hJ : forall z, R z -> jl z <= pe J z.length) :
    CompF R (fun z => iterL NX (jl z) (encZ (X z) (st0 (C0 z)))) := by
  have c0 : CompF R (fun z => encZ (X z) (st0 (C0 z))) :=
    cf_pack R X (fun _ => [true, false, false]) C0 (fun _ => []) (fun _ => []) cX (cf_const R _) cC
      (cf_const R _) (cf_const R _)
  refine cf_iterG R ZP NX _ _ jl cf_NX c0 cj (fun _ _ => rfl) (bndB J) (fun z hz i hi => ?_)
  rw [it_val]
  refine ⟨⟨X z, _, rfl⟩, ?_⟩
  exact traj_len (X z) (C0 z) z.length i (pe J z.length) (hX z hz) (hC z hz)
    (Nat.le_of_lt (Nat.lt_of_lt_of_le hi (hJ z hz)))

theorem run_val (xl c : List Bool) (n : Nat) : iterL NX n (encZ xl (st0 c)) = encZ xl (itN xl n (st0 c)) :=
  it_val xl n (st0 c)

end Found.Pnp959

#print axioms Found.Pnp959.traj_len
#print axioms Found.Pnp959.cf_run
#print axioms Found.Pnp959.run_val
