/-
  T330 piece 3141. found/Pnp3141 -- chain 3, step C3-7 s4 (TLA9f-16f, route R2): the seed field trace as a TL term.
  qaddT, qoneT and qzeroT reduce mapMT (addRT a b) p, [1 mod p] and [] by remT and trim (den_qaddT = qaddN,
  den_qoneT = qoneN, den_qzeroT = qzeroN of Pnp3140). trcT c ng p d E runs E rounds of acc := qaddT c (powT qoneT acc
  ... p) from qzeroT, carrying (c, ng, p, d) in the state, so its meaning is trcN q (g0 :: g) c E (den_trcT), and with
  vl_trc this is the Frobenius trace of the seed field.
    * qaddT, den_qaddT, qoneT, den_qoneT, qzeroT, den_qzeroT, ST, stepT, trcT, trc_run, den_trcT.
  CIC dependence: none.
-/
import found.Pnp3140
namespace Found.Pnp3141
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3053 (modT cnt cnt_md)
open Found.Pnp3055 (mapMT den_mapMT mapMod_md mapMd den_modC)
open Found.Pnp3057 (mulL)
open Found.Pnp3116 (divN)
open Found.Pnp3124 (remT rem_divT)
open Found.Pnp3132 (trimN)
open Found.Pnp3134 (addRT den_addRT)
open Found.Pnp3136 (trimT den_trimT)
open Found.Pnp3138 (powN powT den_powT)
open Found.Pnp3140 (addMN qaddN qoneN qzeroN trcN)
open LibMod (md)

section
variable {G : List Ty}

abbrev LN : Ty := .list .nat

/-- the seed field sum as a TL term. -/
def qaddT (a b ng : Tm G LN) (p d : Tm G .nat) : Tm G LN := trimT (remT (trimT (mapMT (addRT a b) p)) ng p d)

theorem den_qaddT (q g0 : Nat) (g : List Nat) (a b ng : Tm G LN) (p d : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    den (qaddT a b ng p d) r = qaddN q (g0 :: g) (den a r) (den b r) := by
  unfold qaddT
  rw [den_trimT, rem_divT q g0 g _ ng p d r hp hng hd, den_trimT, den_mapMT, den_addRT, hp]
  exact congrArg (fun z => trimN (divN q (g0 :: g) (trimN z)).2) (mapMod_md (q + 1) (Nat.zero_lt_succ q) _)

/-- the seed field one as a TL term. -/
def qoneT (ng : Tm G LN) (p d : Tm G .nat) : Tm G LN := trimT (remT (trimT (.cons (modT (.succ .zero) p) .nil)) ng p d)

theorem den_qoneT (q g0 : Nat) (g : List Nat) (ng : Tm G LN) (p d : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    den (qoneT ng p d) r = qoneN q (g0 :: g) := by
  unfold qoneT
  rw [den_trimT, rem_divT q g0 g _ ng p d r hp hng hd, den_trimT]
  have hm : den (modT (.succ .zero) p) r = md (q + 1) 1 := by
    rw [den_modC, hp]
    exact cnt_md (q + 1) (Nat.zero_lt_succ q) 1
  show trimN (divN q (g0 :: g) (trimN [den (modT (.succ .zero) p) r])).2 = _
  rw [hm]
  rfl

/-- the seed field zero as a TL term. -/
def qzeroT (ng : Tm G LN) (p d : Tm G .nat) : Tm G LN := trimT (remT .nil ng p d)

theorem den_qzeroT (q g0 : Nat) (g : List Nat) (ng : Tm G LN) (p d : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    den (qzeroT ng p d) r = qzeroN q (g0 :: g) := by
  unfold qzeroT
  rw [den_trimT, rem_divT q g0 g _ ng p d r hp hng hd]
  rfl

/-- the state (acc, (c, (ng, (p, d)))). -/
abbrev ST : Ty := .prod LN (.prod LN (.prod LN (.prod .nat .nat)))

def stepT : Tm (ST :: .nat :: G) ST :=
  .pair (qaddT (.fst (.snd (.var .z)))
      (powT (qoneT (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z))))))
        (.fst (.var .z)) (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z)))))
        (.snd (.snd (.snd (.snd (.var .z))))) (.fst (.snd (.snd (.snd (.var .z))))))
      (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z))))))
    (.snd (.var .z))

/-- the trace as a TL term. -/
def trcT (c ng : Tm G LN) (p d E : Tm G .nat) : Tm G LN :=
  .fst (.natrec E (.pair (qzeroT ng p d) (.pair c (.pair ng (.pair p d)))) stepT)

theorem trc_run (r : Env G) (q g0 : Nat) (g : List Nat) (C NG : List Nat) (D : Nat)
    (hng : NG = mapMd (q + 1) (mulL q (g0 :: g))) (hd : D = g.length + 1) : forall e : Nat,
    nrec ((qzeroN q (g0 :: g), (C, (NG, (q + 1, D)))) : Ty.D ST)
      (fun i acc => den (G := ST :: .nat :: G) stepT (Env.cons acc (Env.cons i r))) e =
      (trcN q (g0 :: g) C e, (C, (NG, (q + 1, D))))
  | 0 => rfl
  | e + 1 => by
    refine (congrArg (fun s : Ty.D ST => den (G := ST :: .nat :: G) stepT (Env.cons s (Env.cons e r)))
      (trc_run r q g0 g C NG D hng hd e)).trans ?_
    have h := den_qaddT (G := ST :: .nat :: G) q g0 g (.fst (.snd (.var .z)))
      (powT (qoneT (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z))))))
        (.fst (.var .z)) (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z)))))
        (.snd (.snd (.snd (.snd (.var .z))))) (.fst (.snd (.snd (.snd (.var .z))))))
      (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z)))))
      (Env.cons (t := ST) (trcN q (g0 :: g) C e, (C, (NG, (q + 1, D)))) (Env.cons (t := .nat) e r)) rfl (by exact hng) (by exact hd)
    have hpow := den_powT (G := ST :: .nat :: G) q g0 g
      (qoneT (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z))))))
      (.fst (.var .z)) (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z)))))
      (.snd (.snd (.snd (.snd (.var .z))))) (.fst (.snd (.snd (.snd (.var .z)))))
      (Env.cons (t := ST) (trcN q (g0 :: g) C e, (C, (NG, (q + 1, D)))) (Env.cons (t := .nat) e r)) rfl (by exact hng) (by exact hd)
    have hone := den_qoneT (G := ST :: .nat :: G) q g0 g (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z)))))
      (.snd (.snd (.snd (.snd (.var .z)))))
      (Env.cons (t := ST) (trcN q (g0 :: g) C e, (C, (NG, (q + 1, D)))) (Env.cons (t := .nat) e r)) rfl (by exact hng) (by exact hd)
    rw [hone] at hpow
    rw [hpow] at h
    exact congrArg (fun z => (z, (C, (NG, (q + 1, D))))) h

/-- **the meaning of trcT.** -/
theorem den_trcT (q g0 : Nat) (g : List Nat) (c ng : Tm G LN) (p d E : Tm G .nat) (r : Env G)
    (hp : den p r = q + 1) (hng : den ng r = mapMd (q + 1) (mulL q (g0 :: g))) (hd : den d r = g.length + 1) :
    den (trcT c ng p d E) r = trcN q (g0 :: g) (den c r) (den E r) := by
  have hz := den_qzeroT q g0 g ng p d r hp hng hd
  show (nrec ((den (qzeroT ng p d) r, (den c r, (den ng r, (den p r, den d r)))) : Ty.D ST) _ (den E r)).1 = _
  rw [hz, hp]
  exact congrArg Prod.fst (trc_run r q g0 g (den c r) (den ng r) (den d r) hng hd (den E r))

end

end Found.Pnp3141

#print axioms Found.Pnp3141.den_qaddT
#print axioms Found.Pnp3141.den_qoneT
#print axioms Found.Pnp3141.den_qzeroT
#print axioms Found.Pnp3141.trc_run
#print axioms Found.Pnp3141.den_trcT
