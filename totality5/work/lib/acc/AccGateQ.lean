/-
  lib/acc/AccGateQ.lean — T46 shared library, P vs NP cell 5' (round 1600, route F12 for every modulus q): one weighted
  ACC gate of modulus q as AF formulas with MOD q, OR, AND and negation (the modulus-q form of AccGateAF).
  A value v t is carried by formulas e j t (j < q), true exactly when v t is j mod q, and en t, true when v t ≠ 0.
  For weights w and S = sum over t < N of w t * v t:
    sum_testQ  evA (sTQ q e w N r) = [S mod q = r]  for r < q (a negated MOD q gate over repeated inputs)
    gate_q     for any bit P of the output, gFQ computes P (g (S mod q) [S = 0])
    ggQ_spec   an ACC gate of modulus q is read off its own values: h s = ggQ q h (s mod q) [s = 0].
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCircAF2
import lib.TowCoef

namespace LibAccGateQ
open Found.Pnp815 LibMod LibAccPnpBridge LibAccGateAF LibAccCircAF2
open LibAccDep2Sep (gsum)
open LibAccW5SplitG (AccG)
open LibTowCoef renaming beq_lt' → beq_lt, beq_lt → beq_gt

theorem beq_add_succ (b : Nat) : ∀ a : Nat, Nat.beq (a + (b + 1)) a = false
  | 0 => by rw [Nat.zero_add]; rfl
  | a + 1 => by
    show Nat.beq (a + 1 + (b + 1)) (a + 1) = false
    rw [Nat.succ_add]
    exact beq_add_succ b a

/-- **the residue test**: for r, s < q, (q − 1) r + s is 0 mod q exactly when s = r. -/
theorem res_test (q r s : Nat) (hq : 0 < q) (hr : r < q) (hs : s < q) :
    (!(match md q ((q - 1) * r + s) with | 0 => false | _ + 1 => true)) = Nat.beq s r := by
  match q, hq with
  | p + 1, hq =>
  show (!(match md (p + 1) (p * r + s) with | 0 => false | _ + 1 => true)) = Nat.beq s r
  match Nat.lt_or_ge s r with
  | .inl hlt =>
    obtain ⟨d, hd⟩ := Nat.le.dest hlt
    have hrp : s + 1 + d ≤ p := by rw [hd]; exact Nat.le_of_lt_succ hr
    obtain ⟨e, he⟩ := Nat.le.dest hrp
    have E : p * r + s = (s + e + 1) + (p + 1) * (s + d) := by
      rw [← hd, ← he]; lib_nat
    have hlt2 : s + e + 1 < p + 1 := by
      rw [← he]
      exact Nat.succ_le_succ (Nat.le_of_eq (by lib_nat) |> fun h => Nat.le_trans h
        (Nat.add_le_add_right (Nat.le_add_right (s + 1) d) e))
    rw [E, md_add_mul hq, md_of_lt hq hlt2, beq_lt s r hlt]
    rfl
  | .inr hge =>
    obtain ⟨d, hd⟩ := Nat.le.dest hge
    match d with
    | 0 =>
      have es : s = r := hd.symm
      rw [es, LibMod.beq_self]
      have E : p * r + r = 0 + (p + 1) * r := by lib_nat
      rw [E, md_add_mul hq, md_of_lt hq hq]
      rfl
    | d + 1 =>
      have E : p * r + s = (d + 1) + (p + 1) * r := by rw [← hd]; lib_nat
      have hdq : d + 1 < p + 1 := Nat.lt_of_le_of_lt (by rw [← hd]; exact Nat.le_add_left (d + 1) r) hs
      rw [E, md_add_mul hq, md_of_lt hq hdq, ← hd, beq_add_succ d r]
      rfl

/-- for input t with weight a: copies of e j t, md q (j a) times, for j = c, …, 1. -/
def cq (q : Nat) (e : Nat → Nat → AF) (t a : Nat) : Nat → AFL → AFL
  | 0, l => l
  | c + 1, l => repc (e (c + 1) t) (md q ((c + 1) * a)) (cq q e t a c l)

theorem cq_none (x : Nat → Bool) (q : Nat) (e : Nat → Nat → AF) (t a u : Nat) : ∀ c l,
    (∀ j, 1 ≤ j → j ≤ c → evA x (e j t) = false) → cntT x (cq q e t a c l) = cntT x l
  | 0, _, _ => rfl
  | c + 1, l, h => by
    show cntT x (repc (e (c + 1) t) (md q ((c + 1) * a)) (cq q e t a c l)) = cntT x l
    rw [cnt_repc, h (c + 1) (Nat.succ_le_succ (Nat.zero_le c)) (Nat.le_refl _),
      cq_none x q e t a u c l (fun j h1 h2 => h j h1 (Nat.le_succ_of_le h2))]
    show md q ((c + 1) * a) * 0 + cntT x l = cntT x l
    rw [Nat.mul_zero, Nat.zero_add]

theorem cq_one (x : Nat → Bool) (q : Nat) (e : Nat → Nat → AF) (t a u : Nat) (hu : 1 ≤ u) : ∀ c l, u ≤ c →
    (∀ j, 1 ≤ j → j ≤ c → evA x (e j t) = Nat.beq u j) → cntT x (cq q e t a c l) = md q (u * a) + cntT x l
  | 0, _, h, _ => absurd (Nat.le_trans hu h) (Nat.not_succ_le_zero 0)
  | c + 1, l, huc, h => by
    show cntT x (repc (e (c + 1) t) (md q ((c + 1) * a)) (cq q e t a c l)) = _
    rw [cnt_repc, h (c + 1) (Nat.succ_le_succ (Nat.zero_le c)) (Nat.le_refl _)]
    match Nat.lt_or_ge u (c + 1) with
    | .inl hlt =>
      rw [beq_lt u (c + 1) hlt, cq_one x q e t a u hu c l (Nat.le_of_lt_succ hlt)
        (fun j h1 h2 => h j h1 (Nat.le_succ_of_le h2))]
      show md q ((c + 1) * a) * 0 + (md q (u * a) + cntT x l) = _
      rw [Nat.mul_zero, Nat.zero_add]
    | .inr hge =>
      have eu : u = c + 1 := Nat.le_antisymm huc hge
      rw [cq_none x q e t a u c l (fun j h1 h2 => by
        rw [h j h1 (Nat.le_succ_of_le h2), eu]; exact beq_gt j (c + 1) (Nat.lt_succ_of_le h2)), eu, LibMod.beq_self]
      show md q ((c + 1) * a) * 1 + cntT x l = md q ((c + 1) * a) + cntT x l
      rw [Nat.mul_one]

theorem lt_of_le_pred (q j : Nat) (hq : 0 < q) (h : j ≤ q - 1) : j < q := by
  match q, hq with
  | p + 1, _ => exact Nat.lt_succ_of_le h

/-- **the copies for one input count a · v mod q.** -/
theorem cq_md (x : Nat → Bool) (q : Nat) (hq : 0 < q) (e : Nat → Nat → AF) (t a v : Nat) (l : AFL)
    (hc : ∀ j, j < q → evA x (e j t) = Nat.beq (md q v) j) :
    md q (cntT x (cq q e t a (q - 1) l)) = md q (a * v + cntT x l) := by
  have hu := md_lt hq v
  rw [← md_add_l hq (a * v), ← md_mul_r hq a v]
  match hz : md q v with
  | 0 =>
    rw [cq_none x q e t a 0 (q - 1) l (fun j h1 h2 => by
      rw [hc j (lt_of_le_pred q j hq h2), hz]
      match j, h1 with | j + 1, _ => rfl)]
    rw [Nat.mul_zero, md_of_lt hq hq, Nat.zero_add]
  | u + 1 =>
    rw [hz] at hu
    rw [cq_one x q e t a (u + 1) (Nat.succ_le_succ (Nat.zero_le u)) (q - 1) l
      (by match q, hq with | p + 1, _ => exact Nat.le_of_lt_succ hu)
      (fun j _ h2 => by rw [hc j (lt_of_le_pred q j hq h2), hz]),
      md_add_l hq, md_add_l hq, Nat.mul_comm]

/-- the repeated inputs whose count is S mod q. -/
def cntQ (q : Nat) (e : Nat → Nat → AF) (w : Nat → Nat) : Nat → AFL
  | 0 => .nil
  | N + 1 => cq q e N (w N) (q - 1) (cntQ q e w N)

/-- the carrier of the values v below N, for residues j < q. -/
def CarE (x : Nat → Bool) (q : Nat) (e : Nat → Nat → AF) (v : Nat → Nat) (N : Nat) : Prop :=
  ∀ t, t < N → ∀ j, j < q → evA x (e j t) = Nat.beq (md q (v t)) j

/-- **the count of cntQ is S mod q.** -/
theorem cnt_cntQ (x : Nat → Bool) (q : Nat) (hq : 0 < q) (e : Nat → Nat → AF) (w v : Nat → Nat) : ∀ N,
    CarE x q e v N → md q (cntT x (cntQ q e w N)) = md q (gsum (fun t => w t * v t) N)
  | 0, _ => rfl
  | N + 1, hN => by
    show md q (cntT x (cq q e N (w N) (q - 1) (cntQ q e w N))) = md q (gsum (fun t => w t * v t) N + w N * v N)
    rw [cq_md x q hq e N (w N) (v N) _ (hN N (Nat.lt_succ_self N)), ← md_add_r hq (w N * v N),
      cnt_cntQ x q hq e w v N (fun t ht => hN t (Nat.lt_succ_of_lt ht)), md_add_r hq, Nat.add_comm]

/-- the test S mod q = r. -/
def sTQ (q : Nat) (e : Nat → Nat → AF) (w : Nat → Nat) (N r : Nat) : AF :=
  .neg (.modG q (repc ttF ((q - 1) * r) (cntQ q e w N)))

/-- **the sum test.** -/
theorem sum_testQ (x : Nat → Bool) (q : Nat) (hq : 0 < q) (e : Nat → Nat → AF) (w v : Nat → Nat) (N r : Nat)
    (hr : r < q) (hN : CarE x q e v N) :
    evA x (sTQ q e w N r) = Nat.beq (md q (gsum (fun t => w t * v t) N)) r := by
  show (!(evA x (.modG q (repc ttF ((q - 1) * r) (cntQ q e w N))))) = _
  rw [ev_modG x q _ hq, cnt_repc]
  show (!(match md q ((q - 1) * r * 1 + cntT x (cntQ q e w N)) with | 0 => false | _ + 1 => true)) = _
  rw [Nat.mul_one, ← md_add_r hq, cnt_cntQ x q hq e w v N hN, md_add_r hq, ← md_add_r hq ((q - 1) * r)]
  exact res_test q r _ hq hr (md_lt hq _)

/-- the guarded cases of the output table for residues below R. -/
def osL (P : Nat → Bool) (g : Nat → Bool → Nat) (s : Nat → AF) (z : AF) : Nat → AFL
  | 0 => .nil
  | r + 1 => .cons (cs (P (g r true)) (s r) z) (.cons (cs (P (g r false)) (s r) (.neg z)) (osL P g s z r))

theorem any_osL_ge (x : Nat → Bool) (P : Nat → Bool) (g : Nat → Bool → Nat) (s : Nat → AF) (z : AF) (m : Nat) :
    ∀ R, R ≤ m → (∀ r, r < R → evA x (s r) = Nat.beq m r) → anyA x (osL P g s z R) = false
  | 0, _, _ => rfl
  | R + 1, hR, hs => by
    show ((evA x (cs (P (g R true)) (s R) z)) || ((evA x (cs (P (g R false)) (s R) (.neg z))) ||
      anyA x (osL P g s z R))) = false
    rw [ev_cs, ev_cs, hs R (Nat.lt_succ_self R), beq_gt R m hR,
      any_osL_ge x P g s z m R (Nat.le_of_succ_le hR) (fun r hr => hs r (Nat.lt_succ_of_lt hr))]
    cases P (g R true) <;> cases P (g R false) <;> rfl

theorem any_osL (x : Nat → Bool) (P : Nat → Bool) (g : Nat → Bool → Nat) (s : Nat → AF) (z : AF) (m : Nat) :
    ∀ R, m < R → (∀ r, r < R → evA x (s r) = Nat.beq m r) → anyA x (osL P g s z R) = P (g m (evA x z))
  | 0, h, _ => absurd h (Nat.not_lt_zero m)
  | R + 1, hR, hs => by
    show ((evA x (cs (P (g R true)) (s R) z)) || ((evA x (cs (P (g R false)) (s R) (.neg z))) ||
      anyA x (osL P g s z R))) = _
    rw [ev_cs, ev_cs, hs R (Nat.lt_succ_self R)]
    have hs' : ∀ r, r < R → evA x (s r) = Nat.beq m r := fun r hr => hs r (Nat.lt_succ_of_lt hr)
    match Nat.lt_or_ge m R with
    | .inl hlt =>
      rw [beq_lt m R hlt, any_osL x P g s z m R hlt hs']
      cases P (g R true) <;> cases P (g R false) <;> rfl
    | .inr hge =>
      have em : m = R := Nat.le_antisymm (Nat.le_of_lt_succ hR) hge
      rw [any_osL_ge x P g s z m R hge hs', em, LibMod.beq_self]
      show (P (g R true) && (true && evA x z) || (P (g R false) && (true && !(evA x z)) || false)) = P (g R (evA x z))
      cases evA x z <;> cases P (g R true) <;> cases P (g R false) <;> rfl

/-- the formula for the bit P of a gate of modulus q. -/
def gFQ (q : Nat) (P : Nat → Bool) (g : Nat → Bool → Nat) (e : Nat → Nat → AF) (en : Nat → AF) (w : Nat → Nat)
    (N : Nat) : AF :=
  .orG (osL P g (fun r => sTQ q e w N r) (zT2 en w N) q)

/-- **one ACC gate of modulus q as AF formulas.** -/
theorem gate_q (x : Nat → Bool) (q : Nat) (hq : 0 < q) (P : Nat → Bool) (g : Nat → Bool → Nat) (e : Nat → Nat → AF)
    (en : Nat → AF) (w v : Nat → Nat) (N : Nat) (hN : CarE x q e v N)
    (hn : ∀ t, t < N → evA x (en t) = !(Nat.beq (v t) 0)) :
    evA x (gFQ q P g e en w N) =
      P (g (md q (gsum (fun t => w t * v t) N)) (Nat.beq (gsum (fun t => w t * v t) N) 0)) := by
  show anyA x (osL P g (fun r => sTQ q e w N r) (zT2 en w N) q) = _
  rw [any_osL x P g _ _ _ q (md_lt hq _) (fun r hr => sum_testQ x q hq e w v N r hr hN), zero_test2 x en w v N hn]

/-- the gate table read off the gate itself (modulus q). -/
def ggQ (q : Nat) (hh : Nat → Nat) (r : Nat) (z : Bool) : Nat :=
  match z with
  | true => hh 0
  | false => hh (r + q)

/-- **an ACC gate of modulus q is its own table.** -/
theorem ggQ_spec (q : Nat) (hq : 0 < q) (hh : Nat → Nat) (hA : AccG q hh) :
    ∀ s, hh s = ggQ q hh (md q s) (Nat.beq s 0) := by
  obtain ⟨g, hg⟩ := hA
  intro s
  match s with
  | 0 => rfl
  | k + 1 =>
    show hh (k + 1) = hh (md q (k + 1) + q)
    rw [hg (k + 1), hg (md q (k + 1) + q)]
    have e1 : md q (md q (k + 1) + q) = md q (k + 1) := by
      rw [show md q (k + 1) + q = md q (k + 1) + q * 1 from by rw [Nat.mul_one], md_add_mul hq, md_md hq]
    have e2 : Nat.beq (md q (k + 1) + q) 0 = false := by
      match q, hq with
      | p + 1, _ => rfl
    rw [e1, e2]
    rfl

end LibAccGateQ

#print axioms LibAccGateQ.beq_add_succ
#print axioms LibAccGateQ.res_test
#print axioms LibAccGateQ.cq_none
#print axioms LibAccGateQ.cq_one
#print axioms LibAccGateQ.lt_of_le_pred
#print axioms LibAccGateQ.cq_md
#print axioms LibAccGateQ.cnt_cntQ
#print axioms LibAccGateQ.sum_testQ
#print axioms LibAccGateQ.any_osL_ge
#print axioms LibAccGateQ.any_osL
#print axioms LibAccGateQ.gate_q
#print axioms LibAccGateQ.ggQ_spec
