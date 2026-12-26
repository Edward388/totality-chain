/-
  T330 piece 3143. found/Pnp3143 -- chain 3, step C3-7 s4 (TLA9f-16h, route R2): the cast and the coefficient search
  of the seed field as TL terms. castT n runs n rounds of acc := qaddT qoneT acc from qzeroT, carrying (ng, p, d), so
  den_castT = castVN of Pnp3142. idxT tv n runs n rounds whose round i keeps i when eqLT (castT i) tv holds (Pnp3066)
  and the old answer otherwise, so den_idxT = idxN; with vl_idxA this is window 4's idxA.
    * SC, stepC, castT, cast_run, den_castT, SI, stepI, idxT, idx_run, den_idxT.
  CIC dependence: none.
-/
import found.Pnp3142
namespace Found.Pnp3143
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3066 (eqLT eqLT_iff eqL_self eq_of_eqL)
open Found.Pnp3141 (qaddT den_qaddT qoneT den_qoneT qzeroT den_qzeroT)
open Found.Pnp3142 (castVN idxN bool_eq)

section
variable {G : List Ty}

abbrev LN : Ty := .list .nat

/-- the state (acc, (ng, (p, d))). -/
abbrev SC : Ty := .prod LN (.prod LN (.prod .nat .nat))

def stepC : Tm (SC :: .nat :: G) SC :=
  .pair (qaddT (qoneT (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.var .z)))))
      (.fst (.var .z)) (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.var .z)))))
    (.snd (.var .z))

/-- castN of the seed field as a TL term. -/
def castT (ng : Tm G LN) (p d n : Tm G .nat) : Tm G LN := .fst (.natrec n (.pair (qzeroT ng p d) (.pair ng (.pair p d))) stepC)

theorem cast_run (r : Env G) (q g0 : Nat) (g NG : List Nat) (D : Nat)
    (hng : NG = mapMd (q + 1) (mulL q (g0 :: g))) (hd : D = g.length + 1) : forall n : Nat,
    nrec ((Found.Pnp3140.qzeroN q (g0 :: g), (NG, (q + 1, D))) : Ty.D SC)
      (fun i acc => den (G := SC :: .nat :: G) stepC (Env.cons acc (Env.cons i r))) n =
      (castVN q (g0 :: g) n, (NG, (q + 1, D)))
  | 0 => rfl
  | n + 1 => by
    refine (congrArg (fun s : Ty.D SC => den (G := SC :: .nat :: G) stepC (Env.cons s (Env.cons n r)))
      (cast_run r q g0 g NG D hng hd n)).trans ?_
    have h := den_qaddT (G := SC :: .nat :: G) q g0 g
      (qoneT (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.var .z)))))
      (.fst (.var .z)) (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.var .z))))
      (Env.cons (t := SC) (castVN q (g0 :: g) n, (NG, (q + 1, D))) (Env.cons (t := .nat) n r)) rfl (by exact hng) (by exact hd)
    have h1 := den_qoneT (G := SC :: .nat :: G) q g0 g (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z))))
      (.snd (.snd (.snd (.var .z))))
      (Env.cons (t := SC) (castVN q (g0 :: g) n, (NG, (q + 1, D))) (Env.cons (t := .nat) n r)) rfl (by exact hng) (by exact hd)
    rw [h1] at h
    exact congrArg (fun z => (z, (NG, (q + 1, D)))) h

/-- **the meaning of castT.** -/
theorem den_castT (q g0 : Nat) (g : List Nat) (ng : Tm G LN) (p d n : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    den (castT ng p d n) r = castVN q (g0 :: g) (den n r) := by
  have hz := den_qzeroT q g0 g ng p d r hp hng hd
  show (nrec ((den (qzeroT ng p d) r, (den ng r, (den p r, den d r))) : Ty.D SC) _ (den n r)).1 = _
  rw [hz, hp]
  exact congrArg Prod.fst (cast_run r q g0 g (den ng r) (den d r) hng hd (den n r))

/-- the state (answer, (tv, (ng, (p, d)))). -/
abbrev SI : Ty := .prod .nat (.prod LN (.prod LN (.prod .nat .nat)))

def stepI : Tm (SI :: .nat :: G) SI :=
  .pair (.ite (eqLT (castT (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z)))))
        (.snd (.snd (.snd (.snd (.var .z))))) (.var (.s .z))) (.fst (.snd (.var .z))))
      (.var (.s .z)) (.fst (.var .z)))
    (.snd (.var .z))

/-- the coefficient search as a TL term. -/
def idxT (tv ng : Tm G LN) (p d n : Tm G .nat) : Tm G .nat :=
  .fst (.natrec n (.pair .zero (.pair tv (.pair ng (.pair p d)))) stepI)

theorem bite_cond {A : Type} (x y : A) : forall b : Bool, bite x y b = cond b x y
  | true => rfl
  | false => rfl

theorem idx_run (r : Env G) (q g0 : Nat) (g TV NG : List Nat) (D : Nat)
    (hng : NG = mapMd (q + 1) (mulL q (g0 :: g))) (hd : D = g.length + 1) : forall n : Nat,
    nrec (((0 : Nat), (TV, (NG, (q + 1, D)))) : Ty.D SI)
      (fun i acc => den (G := SI :: .nat :: G) stepI (Env.cons acc (Env.cons i r))) n =
      (idxN q (g0 :: g) TV n, (TV, (NG, (q + 1, D))))
  | 0 => rfl
  | n + 1 => by
    refine (congrArg (fun s : Ty.D SI => den (G := SI :: .nat :: G) stepI (Env.cons s (Env.cons n r)))
      (idx_run r q g0 g TV NG D hng hd n)).trans ?_
    have hc := den_castT (G := SI :: .nat :: G) q g0 g (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z)))))
        (.snd (.snd (.snd (.snd (.var .z))))) (.var (.s .z))
        (Env.cons (t := SI) (idxN q (g0 :: g) TV n, (TV, (NG, (q + 1, D)))) (Env.cons (t := .nat) n r)) rfl (by exact hng) (by exact hd)
    have he : den (G := SI :: .nat :: G) (eqLT (castT (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z)))))
        (.snd (.snd (.snd (.snd (.var .z))))) (.var (.s .z))) (.fst (.snd (.var .z))))
        (Env.cons (t := SI) (idxN q (g0 :: g) TV n, (TV, (NG, (q + 1, D)))) (Env.cons (t := .nat) n r)) =
        Found.Pnp3066.eqL (castVN q (g0 :: g) n) TV := by
      refine bool_eq (P := castVN q (g0 :: g) n = TV) _ _ ((eqLT_iff _ _ _).trans ?_) ?_
      · rw [hc]
        exact Iff.rfl
      · exact ⟨eq_of_eqL _ _, fun e => by rw [e]; exact eqL_self _⟩
    show ((bite n (idxN q (g0 :: g) TV n) (den (G := SI :: .nat :: G) (eqLT (castT (.fst (.snd (.snd (.var .z))))
        (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z))))) (.var (.s .z))) (.fst (.snd (.var .z))))
        (Env.cons (t := SI) (idxN q (g0 :: g) TV n, (TV, (NG, (q + 1, D)))) (Env.cons (t := .nat) n r))),
      (TV, (NG, (q + 1, D)))) : Ty.D SI) = _
    rw [he]
    exact congrArg (fun z : Nat => ((z, (TV, (NG, (q + 1, D)))) : Ty.D SI)) (bite_cond (A := Nat) n (idxN q (g0 :: g) TV n) _)

/-- **the meaning of idxT.** -/
theorem den_idxT (q g0 : Nat) (g : List Nat) (tv ng : Tm G LN) (p d n : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    den (idxT tv ng p d n) r = idxN q (g0 :: g) (den tv r) (den n r) := by
  show (nrec (((0 : Nat), (den tv r, (den ng r, (den p r, den d r)))) : Ty.D SI) _ (den n r)).1 = _
  rw [hp]
  exact congrArg Prod.fst (idx_run r q g0 g (den tv r) (den ng r) (den d r) hng hd (den n r))

end

end Found.Pnp3143

#print axioms Found.Pnp3143.cast_run
#print axioms Found.Pnp3143.den_castT
#print axioms Found.Pnp3143.bite_cond
#print axioms Found.Pnp3143.idx_run
#print axioms Found.Pnp3143.den_idxT
