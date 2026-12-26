/-
  T330 piece 3138. found/Pnp3138 -- chain 3, step C3-7 s4 (TLA9f-16d, route R2): the seed field sum and powers as TL
  terms. addLT a b p = mapMT (addRT a b) p has the meaning addLN q a b on reduced lists (den_addLT, by mapMd_addRS of
  Pnp3134). powT o a ng p d e runs e rounds of acc := qmulT acc a (Pnp3136), carrying (a, ng, p, d) in the state, so
  its meaning is the e-fold product powN q (g0 :: g) a e o (den_powT).
    * addLT, den_addLT, powN, SP, stepP, powT, pow_run, den_powT.
  CIC dependence: none.
-/
import found.Pnp3136
namespace Found.Pnp3138
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3055 (mapMT den_mapMT mapMod_md mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3132 (addLN qmulN)
open Found.Pnp3134 (addRT den_addRT Red mapMd_addRS)
open Found.Pnp3136 (qmulT den_qmulT)

/-- e-fold product on values: acc := qmulN acc a, e times, from o. -/
def powN (q : Nat) (g a : List Nat) (o : List Nat) : Nat -> List Nat
  | 0 => o
  | e + 1 => qmulN q g (powN q g a o e) a

section
variable {G : List Ty}

abbrev LN : Ty := .list .nat

/-- the seed field sum on value lists, as a TL term. -/
def addLT (a b : Tm G LN) (p : Tm G .nat) : Tm G LN := mapMT (addRT a b) p

/-- **the meaning of addLT.** -/
theorem den_addLT (q : Nat) (a b : Tm G LN) (p : Tm G .nat) (r : Env G) (hp : den p r = q + 1)
    (ha : Red (q + 1) (den a r)) (hb : Red (q + 1) (den b r)) :
    den (addLT a b p) r = addLN q (den a r) (den b r) := by
  unfold addLT
  rw [den_mapMT, den_addRT, hp]
  exact (mapMod_md (q + 1) (Nat.zero_lt_succ q) _).trans (mapMd_addRS q _ _ ha hb)

/-- the state (acc, (a, (ng, (p, d)))). -/
abbrev SP : Ty := .prod LN (.prod LN (.prod LN (.prod .nat .nat)))

def stepP : Tm (SP :: .nat :: G) SP :=
  .pair (qmulT (.fst (.var .z)) (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z))))
      (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z))))))
    (.snd (.var .z))

/-- e rounds of multiplying by a, from o. -/
def powT (o a ng : Tm G LN) (p d e : Tm G .nat) : Tm G LN :=
  .fst (.natrec e (.pair o (.pair a (.pair ng (.pair p d)))) stepP)

theorem pow_run (r : Env G) (q g0 : Nat) (g : List Nat) (A NG o : List Nat) (D : Nat)
    (hng : NG = mapMd (q + 1) (mulL q (g0 :: g))) (hd : D = g.length + 1) : forall e : Nat,
    nrec ((o, (A, (NG, (q + 1, D)))) : Ty.D SP) (fun i acc => den (G := SP :: .nat :: G) stepP (Env.cons acc (Env.cons i r))) e =
      (powN q (g0 :: g) A o e, (A, (NG, (q + 1, D))))
  | 0 => rfl
  | e + 1 => by
    refine (congrArg (fun s : Ty.D SP => den (G := SP :: .nat :: G) stepP (Env.cons s (Env.cons e r)))
      (pow_run r q g0 g A NG o D hng hd e)).trans ?_
    have h := den_qmulT (G := SP :: .nat :: G) q g0 g (.fst (.var .z)) (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z))))
      (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z)))))
      (Env.cons (t := SP) (powN q (g0 :: g) A o e, (A, (NG, (q + 1, D)))) (Env.cons (t := .nat) e r)) rfl (by exact hng) (by exact hd)
    exact congrArg (fun z => (z, (A, (NG, (q + 1, D))))) h

/-- **the meaning of powT.** -/
theorem den_powT (q g0 : Nat) (g : List Nat) (o a ng : Tm G LN) (p d e : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    den (powT o a ng p d e) r = powN q (g0 :: g) (den a r) (den o r) (den e r) := by
  show (nrec ((den o r, (den a r, (den ng r, (den p r, den d r)))) : Ty.D SP) _ (den e r)).1 = _
  rw [hp]
  exact congrArg Prod.fst (pow_run r q g0 g (den a r) (den ng r) (den o r) (den d r) hng hd (den e r))

end

end Found.Pnp3138

#print axioms Found.Pnp3138.den_addLT
#print axioms Found.Pnp3138.pow_run
#print axioms Found.Pnp3138.den_powT
