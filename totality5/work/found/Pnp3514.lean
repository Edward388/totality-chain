/-
  T330 piece 3514. found/Pnp3514 -- chain 3, step c5d-13i: the fields of the msOf loop state in closed form.
  After j steps from (Gl, Bd, D, N, []), the layer field is Gl with j heads removed (tlN j Gl) and the bound, D and N
  fields are given by the plain recursion dnS on (Bd, D, N) (msSt_fields). So the numeric hypotheses of vb_msOfT
  (Pnp3512) at step j are statements about dnS j only.
    * tlN, dnS, msSt_fields.
  CIC dependence: none.
-/
import found.Pnp3512
namespace Found.Pnp3514
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3306 (glTy)
open Found.Pnp3308 (msTy stepMT stepM den_stepMT)
open Found.Pnp3512 (msSt)

/-- remove j heads. -/
def tlN {a : Type} : Nat -> List a -> List a
  | 0, l => l
  | j + 1, l => lcase [] (fun _ t => t) (tlN j l)

/-- the bound, D and N fields after j steps. -/
def dnS (B : List (Nat × Nat)) (D N : Nat) : Nat -> List (Nat × Nat) × (Nat × Nat)
  | 0 => (B, (D, N))
  | j + 1 => (LibAccDepthBd.tlB (dnS B D N j).1,
      (Nat.mul (dnS B D N j).2.1 (Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 (dnS B D N j).2.2))
        (LibAccDepthBd.hdB (dnS B D N j).1).1),
       Nat.mul (dnS B D N j).2.2 (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 (dnS B D N j).2.2)
        (LibAccDepthBd.hdB (dnS B D N j).1).2) (dnS B D N j).2.1)))

variable {G : List Ty}

/-- **the loop state in closed form.** -/
theorem msSt_fields (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat) (r : Env G) :
    forall j, (msSt Gt Bt Dt Nt r j).1 = tlN j (den Gt r) /\
      (msSt Gt Bt Dt Nt r j).2.1 = (dnS (den Bt r) (den Dt r) (den Nt r) j).1 /\
      (msSt Gt Bt Dt Nt r j).2.2.1 = (dnS (den Bt r) (den Dt r) (den Nt r) j).2.1 /\
      (msSt Gt Bt Dt Nt r j).2.2.2.1 = (dnS (den Bt r) (den Dt r) (den Nt r) j).2.2
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | j + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := msSt_fields Gt Bt Dt Nt r j
    have e : msSt Gt Bt Dt Nt r (j + 1) = stepM (msSt Gt Bt Dt Nt r j) := den_stepMT _ j r
    rw [e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show lcase [] (fun _ t => t) (msSt Gt Bt Dt Nt r j).1 = lcase [] (fun _ t => t) (tlN j (den Gt r))
      rw [h1]
    · show LibAccDepthBd.tlB (msSt Gt Bt Dt Nt r j).2.1 = LibAccDepthBd.tlB (dnS (den Bt r) (den Dt r) (den Nt r) j).1
      rw [h2]
    · show Nat.mul (msSt Gt Bt Dt Nt r j).2.2.1 (Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 (msSt Gt Bt Dt Nt r j).2.2.2.1))
          (LibAccDepthBd.hdB (msSt Gt Bt Dt Nt r j).2.1).1) = _
      rw [h2, h3, h4]; rfl
    · show Nat.mul (msSt Gt Bt Dt Nt r j).2.2.2.1 (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 (msSt Gt Bt Dt Nt r j).2.2.2.1)
          (LibAccDepthBd.hdB (msSt Gt Bt Dt Nt r j).2.1).2) (msSt Gt Bt Dt Nt r j).2.2.1) = _
      rw [h2, h3, h4]; rfl

end Found.Pnp3514

#print axioms Found.Pnp3514.msSt_fields
