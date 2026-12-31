/-
  T330 piece 3659. found/Pnp3659 -- chain 3, step c5d-15m: the value bound of the range term and of the front tuple.
  rngT n (Pnp3347) builds rng n by appending [i] at round i. Every round value is a prefix of the final one, so its
  code is at most the final code (rng_mono); the appended element i is an entry of the next round value, so it codes
  within it. Hence rngT n has value bound V when n does and rng (den n) codes in at most V bits (vb_rngT). The front
  tuple tupT k e B t pairs rngT (k + 1), k + 1, e + 1, e + 1, B and t; each part codes within the tuple (cl, cr of
  Pnp3404), so it has value bound V when k, e, B, t do and the tuple codes in at most V bits (vb_tupT).
    * accR, rng_step, rng_mono, vb_rngT, vb_succ, vb_tupT.
  Lean 4 core only, proofs by hand, no axioms.
-/
import found.Pnp3347
import found.Pnp3456

namespace Found.Pnp3659
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (appT den_app)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3347 (rngT tupT qTy)

variable {G : List Ty}

/-- the value after j rounds. -/
def accR (r : Env G) (j : Nat) : Ty.D (.list .nat) :=
  nrec ([] : Ty.D (.list .nat)) (fun i acc => den (appT (G := Ty.list Ty.nat :: Ty.nat :: G) (.var .z) (.cons (.var (.s .z)) .nil))
    (Env.cons (t := Ty.list Ty.nat) acc (Env.cons (t := Ty.nat) i r))) j

theorem rng_step (r : Env G) (j : Nat) :
    (cV (vc (.list .nat) (accR r j))).length <= (cV (vc (.list .nat) (accR r (j + 1)))).length := by
  show (cV (vc (.list .nat) (accR r j))).length <=
    (cV (vc (.list .nat) (den (appT (G := Ty.list Ty.nat :: Ty.nat :: G) (.var .z) (.cons (.var (.s .z)) .nil))
      (Env.cons (t := Ty.list Ty.nat) (accR r j) (Env.cons (t := Ty.nat) j r))))).length
  rw [den_app]
  exact Found.Pnp3155.code_app_l .nat _ (accR r j)

theorem rng_mono (r : Env G) (j k : Nat) (h : j <= k) :
    (cV (vc (.list .nat) (accR r j))).length <= (cV (vc (.list .nat) (accR r k))).length := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (rng_step r _)

/-- **the value bound of the range term.** -/
theorem vb_rngT (V : Nat) (n : Tm G .nat) (r : Env G) (hn : VB V n r)
    (hV : (cV (vc (.list .nat) (den (rngT n) r))).length <= V) : VB V (rngT n) r := by
  have hfin : (cV (vc (.list .nat) (accR r (den n r)))).length <= V := hV
  refine ⟨hV, hn, Nat.le_trans (Found.Pnp3155.code_nil_le .nat _) hfin, fun j hj => ?_⟩
  have ha : (cV (vc (.list .nat) (accR r j))).length <= V := Nat.le_trans (rng_mono r j _ (Nat.le_of_lt hj)) hfin
  have h1 : (cV (vc (.list .nat) (accR r (j + 1)))).length <= V := Nat.le_trans (rng_mono r (j + 1) _ hj) hfin
  have e1 : accR r (j + 1) = List.append (accR r j) [j] :=
    den_app (.var .z) (.cons (.var (.s .z)) .nil) (Env.cons (t := Ty.list Ty.nat) (accR r j) (Env.cons (t := Ty.nat) j r))
  have happ : (cV (vc (.list .nat) (List.append (accR r j) [j]))).length <= V :=
    Nat.le_trans (Nat.le_of_eq (congrArg (fun l => (cV (vc (.list .nat) l)).length) e1.symm)) h1
  have hc : (cV (vc (.list .nat) [j])).length <= V := Nat.le_trans (Found.Pnp3154.code_app_r .nat _ _) happ
  have hj1 : (cV (vc .nat j)).length <= V := Nat.le_trans (Found.Pnp3445.code_head .nat j []) hc
  have hnil : (cV (vc (.list .nat) ([] : List Nat))).length <= V := Nat.le_trans (Found.Pnp3155.code_nil_le .nat _) hc
  exact Found.Pnp3003.vb_app V (.var .z) (.cons (.var (.s .z)) .nil) _ ha ⟨hc, hj1, hnil⟩ happ

theorem vb_succ (V : Nat) (k : Tm G .nat) (r : Env G) (hk : VB V k r)
    (h : (cV (vc .nat (Nat.succ (den k r)))).length <= V) : VB V (.succ k) r := ⟨h, hk⟩

/-- **the value bound of the front tuple.** -/
theorem vb_tupT (V : Nat) (k e B t : Tm G .nat) (r : Env G) (hk : VB V k r) (he : VB V e r) (hB : VB V B r)
    (ht : VB V t r) (hc : (cV (vc qTy (den (tupT k e B t) r))).length <= V) : VB V (tupT k e B t) r := by
  have p1 := Nat.le_trans (Found.Pnp3404.cr (den (tupT k e B t) r)) hc
  have p2 := Nat.le_trans (Found.Pnp3404.cr (den (tupT k e B t) r).2) p1
  have p3 := Nat.le_trans (Found.Pnp3404.cr (den (tupT k e B t) r).2.2) p2
  have p4 := Nat.le_trans (Found.Pnp3404.cr (den (tupT k e B t) r).2.2.2) p3
  have c0 := Nat.le_trans (Found.Pnp3404.cl (den (tupT k e B t) r)) hc
  have c1 := Nat.le_trans (Found.Pnp3404.cl (den (tupT k e B t) r).2) p1
  have c2 := Nat.le_trans (Found.Pnp3404.cl (den (tupT k e B t) r).2.2) p2
  have c3 := Nat.le_trans (Found.Pnp3404.cl (den (tupT k e B t) r).2.2.2) p3
  have hsk : VB V (.succ k) r := vb_succ V k r hk c1
  have hse : VB V (.succ e) r := vb_succ V e r he c2
  exact ⟨hc, vb_rngT V (.succ k) r hsk c0, p1, hsk, p2, hse, p3, vb_succ V e r he c3, p4, hB, ht⟩

end Found.Pnp3659

#print axioms Found.Pnp3659.rng_step
#print axioms Found.Pnp3659.rng_mono
#print axioms Found.Pnp3659.vb_rngT
#print axioms Found.Pnp3659.vb_succ
#print axioms Found.Pnp3659.vb_tupT
