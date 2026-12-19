/-
  lib/DobPlq.lean — T46 shared library: the correlation of two plaquettes separated in time, for finite-group lattice gauge
  theory at strong coupling in any dimension (lib/DobLat).
    tm n d i     the time (first coordinate) of the link with number i
    rr T R i     the distance of the link i above the time T, cut off at R
    rr_step      it changes by at most one inside a plaquette
    pq_osc       the oscillations of a function h(U_p) of a plaquette variable
    plq_decay    p above the time T + R, p' below the time T, observables f = h(U_p) and g = h'(U_p'), h ≤ G:
                 q^R |Z Σ π g f - (Σ π g)(Σ π f)| ≤ 4 U Z (Σ π g)
                 under 6 (d - 1) e (2 a + e) < (a + e)^2 and (a + e)^2 G + 6 (d - 1) e (2 a + e) q U ≤ (a + e)^2 U
    plq_check    both conditions hold in dimension 4 for a = 100, e = 1, G = 1, q = 2, U = 4
  The correlation decays at least like q^(-R) in the time distance R, uniformly in the volume, at fixed strong coupling and for
  finite groups; no statement on the spectrum of a transfer operator is made.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DobLat

namespace LibDobPlq
open LibSum LibSemi LibKernelMix LibDobProd LibDobrushin LibDobChain LibDobGraph LibDobRatio LibDobGibbs LibDobScan LibKernelProd LibDobPair LibDobFac LibDobGauge LibPlqCount LibLatBox LibDobLat

/-! ## Truncated differences -/

theorem ex_up : ∀ h T, ex (h + 1) T ≤ ex h T + 1
  | 0, 0 => Nat.le_refl _
  | 0, T + 1 => by show ex 0 T ≤ 1; exact Nat.zero_le 1
  | _ + 1, 0 => Nat.le_refl _
  | h + 1, T + 1 => ex_up h T

theorem ex_mono1 : ∀ h T, ex h T ≤ ex (h + 1) T
  | 0, _ => Nat.zero_le _
  | h + 1, 0 => Nat.le_succ (h + 1)
  | h + 1, T + 1 => ex_mono1 h T

theorem ex_small : ∀ h T, h ≤ T → ex h T = 0
  | 0, _, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | h + 1, T + 1, k => ex_small h T (Nat.le_of_succ_le_succ k)

theorem mn_mono : ∀ R b c, b ≤ c → mn R b ≤ mn R c
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, 0, _, _ => Nat.zero_le _
  | _ + 1, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | R + 1, b + 1, c + 1, h => Nat.succ_le_succ (mn_mono R b c (Nat.le_of_succ_le_succ h))

theorem mn_up : ∀ R b, mn R (b + 1) ≤ mn R b + 1
  | 0, _ => Nat.zero_le _
  | R + 1, 0 => by show mn R 0 + 1 ≤ 0 + 1; rw [mn_zero]; exact Nat.le_refl 1
  | R + 1, b + 1 => Nat.succ_le_succ (mn_up R b)

theorem mn_full : ∀ R k, mn R (R + k) = R
  | 0, _ => rfl
  | R + 1, k => by rw [show R + 1 + k = R + k + 1 by lib_nat]; exact congrArg (· + 1) (mn_full R k)

/-! ## The time of a link -/

def hd : List Nat → Nat
  | [] => 0
  | a :: _ => a

def tm (n d i : Nat) : Nat := LibMod.md n (LibMod.dv d i)

theorem tm_code (n d i : Nat) (y : List Nat) (σ : Nat) (h : IsC n d i y σ) : tm n d i = hd y := by
  obtain ⟨e, ly, b, s⟩ := h
  have u := (LibMod.md_unique (n := d) (a := i) (q := encs n y) (r := σ) s e).2
  show LibMod.md n (LibMod.dv d i) = hd y
  rw [u]
  match y, b, ly with
  | [], _, ly => exact absurd s (by rw [← ly]; exact Nat.not_succ_le_zero σ)
  | a :: x, b, _ => exact (LibMod.md_unique (n := n) (q := encs n x) (r := a) b.1 rfl).1

theorem hd_inc : ∀ (μ : Nat) (x : List Nat), hd (inc μ x) = hd x ∨ hd (inc μ x) = hd x + 1
  | 0, [] => Or.inl rfl
  | _ + 1, [] => Or.inl rfl
  | 0, _ :: _ => Or.inr rfl
  | _ + 1, _ :: _ => Or.inl rfl

theorem hd_on (y : List Nat) (σ : Nat) (p : List Nat × Nat × Nat) (h : On y σ p) : hd y = hd p.1 ∨ hd y = hd p.1 + 1 := by
  rcases h with ⟨_, u | u⟩ | ⟨_, u | u⟩
  · exact Or.inl (by rw [u])
  · rw [u]; exact hd_inc _ _
  · exact Or.inl (by rw [u])
  · rw [u]; exact hd_inc _ _

/-- The times of the links of a plaquette. -/
theorem tm_on (n d : Nat) (p : List Nat × Nat × Nat) (h : Vd n d p) (i : Nat) (hi : i ∈ lks (ori n d p)) : tm n d i = hd p.1 ∨ tm n d i = hd p.1 + 1 := by
  obtain ⟨y, σ, c, o⟩ := mem_on n d p h i hi
  rw [tm_code n d i y σ c]; exact hd_on y σ p o

def rr (n d T R i : Nat) : Nat := mn R (ex (tm n d i) T)

/-- **The cut-off distance changes by at most one inside a plaquette.** -/
theorem rr_step (n d T R : Nat) (p : List Nat × Nat × Nat) (h : Vd n d p) (i j : Nat) (hi : i ∈ lks (ori n d p)) (hj : j ∈ lks (ori n d p)) :
    rr n d T R i ≤ rr n d T R j + 1 := by
  show mn R (ex (tm n d i) T) ≤ mn R (ex (tm n d j) T) + 1
  cases tm_on n d p h i hi with
  | inl a => cases tm_on n d p h j hj with
    | inl b => rw [a, b]; exact Nat.le_succ _
    | inr b => rw [a, b]; exact Nat.le_trans (mn_mono R _ _ (ex_mono1 _ T)) (Nat.le_succ _)
  | inr a => cases tm_on n d p h j hj with
    | inl b => rw [a, b]; exact Nat.le_trans (mn_mono R _ _ (ex_up _ T)) (mn_up R _)
    | inr b => rw [a, b]; exact Nat.le_succ _

theorem rr_far (n d T R : Nat) (p : List Nat × Nat × Nat) (h : Vd n d p) (ht : T + R ≤ hd p.1) (i : Nat) (hi : i ∈ lks (ori n d p)) : rr n d T R i = R := by
  obtain ⟨k, hk⟩ := Nat.le.dest ht
  show mn R (ex (tm n d i) T) = R
  cases tm_on n d p h i hi with
  | inl a => rw [a, ← hk, show T + R + k = T + (R + k) by lib_nat, ex_add, mn_full]
  | inr a => rw [a, ← hk, show T + R + k + 1 = T + (R + (k + 1)) by lib_nat, ex_add, mn_full]

theorem rr_near (n d T R : Nat) (p : List Nat × Nat × Nat) (h : Vd n d p) (ht : hd p.1 < T) (i : Nat) (hi : i ∈ lks (ori n d p)) : rr n d T R i = 0 := by
  show mn R (ex (tm n d i) T) = 0
  cases tm_on n d p h i hi with
  | inl a => rw [a, ex_small _ _ (Nat.le_of_lt ht), mn_zero]
  | inr a => rw [a, ex_small _ _ ht, mn_zero]

/-! ## Plaquette observables -/

variable {X : Type} (x0 : X) (mul : X → X → X) (one : X) (inv : X → X) (n d : Nat)

/-- The function h of the plaquette variable of p. -/
def pq (h : X → Nat) (p : List Nat × Nat × Nat) (t : List X) : Nat := h (hol x0 mul one inv t (ori n d p))

theorem pq_osc (h : X → Nat) (G : Nat) (hG : ∀ x, h x ≤ G) (p : List Nat × Nat × Nat) (j : Nat) (s s' : List X) (k : Df j s s') :
    pq x0 mul one inv n d h p s ≤ pq x0 mul one inv n d h p s' + G * cnt j (lks (ori n d p)) := by
  cases c : cnt j (lks (ori n d p)) with
  | zero => exact Nat.le_of_eq (congrArg h (hol_loc x0 mul one inv j k (ori n d p) c))
  | succ m => exact Nat.le_trans (hG _) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one G).symm)
      (Nat.le_trans (Nat.mul_le_mul (Nat.le_refl G) (Nat.succ_le_succ (Nat.zero_le m))) (Nat.le_add_left _ _)))

theorem pq_upd (h : X → Nat) (p : List Nat × Nat × Nat) (i : Nat) (hi : cnt i (lks (ori n d p)) = 0) (s : List X) (b : X) :
    pq x0 mul one inv n d h p (upd s i b) = pq x0 mul one inv n d h p s := by
  have q := upd_two b (nthD x0 s i) s i
  rw [upd_self] at q
  cases q with
  | inl q => rw [q]
  | inr q => exact congrArg h (hol_loc x0 mul one inv i q (ori n d p) hi)

section Main
variable (φ : X → Nat) (ps : List (List Nat × Nat × Nat)) (hv : ∀ p, p ∈ ps → Vd n d p) (nd : ND ps)
  (l : List X) (F a e : Nat) (h1 : ∀ x, 1 ≤ φ x) (hF : ∀ x, φ x ≤ F) (hφ : ∀ x y, a * φ x ≤ (a + e) * φ y)
  (hl : 0 < l.length) (ha : 0 < a) (N : Nat) (hN : 0 < N) (d' : Nat) (hd' : d = d' + 1)
  (h h' : X → Nat) (T R q U G : Nat) (hG : ∀ x, h x ≤ G) (hq : 1 ≤ q)
  (p p' : List Nat × Nat × Nat) (hp : Vd n d p) (hp' : Vd n d p') (far : T + R ≤ hd p.1) (near : hd p'.1 < T)
  (hw : 6 * d' * (e * (2 * a + e)) < (a + e) * (a + e))
  (hU : (a + e) * (a + e) * G + 6 * d' * (e * (2 * a + e)) * q * U ≤ (a + e) * (a + e) * U)

/-- Sum of an observable against the gauge weight. -/
def av (f : List X → Nat) : Nat := sum natS (fun t => wt x0 mul one inv φ t (oris n d ps) * f t) (cfg l (N + 1))

/-- The partition function. -/
def ZZ : Nat := sum natS (fun t => wt x0 mul one inv φ t (oris n d ps)) (cfg l (N + 1))

include hv nd h1 hF hφ hl ha hN hd' hG hq hp hp' far near hw hU in
/-- **Two plaquettes at time distance R.** -/
theorem plq_decay :
    q ^ R * (ZZ x0 mul one inv n d φ ps l N * av x0 mul one inv n d φ ps l N (fun t => pq x0 mul one inv n d h' p' t * pq x0 mul one inv n d h p t))
      ≤ q ^ R * (av x0 mul one inv n d φ ps l N (pq x0 mul one inv n d h' p') * av x0 mul one inv n d φ ps l N (pq x0 mul one inv n d h p))
        + ZZ x0 mul one inv n d φ ps l N * (av x0 mul one inv n d φ ps l N (pq x0 mul one inv n d h' p') * (U * 4)) ∧
    q ^ R * (av x0 mul one inv n d φ ps l N (pq x0 mul one inv n d h' p') * av x0 mul one inv n d φ ps l N (pq x0 mul one inv n d h p))
      ≤ q ^ R * (ZZ x0 mul one inv n d φ ps l N * av x0 mul one inv n d φ ps l N (fun t => pq x0 mul one inv n d h' p' t * pq x0 mul one inv n d h p t))
        + ZZ x0 mul one inv n d φ ps l N * (av x0 mul one inv n d φ ps l N (pq x0 mul one inv n d h' p') * (U * 4)) := by
  have mem : ∀ (r : List Nat × Nat × Nat) (i : Nat), cnt i (lks (ori n d r)) = 0 ∨ i ∈ lks (ori n d r) := fun r i => by
    cases c : cnt i (lks (ori n d r)) with
    | zero => exact Or.inl rfl
    | succ m => exact Or.inr (cnt_mem i _ (fun z => nomatch (c.symm.trans z)))
  have t := lat_decay x0 mul one inv φ n d ps hv nd l F a e h1 hF hφ hl ha N hN d' hd' (pq x0 mul one inv n d h p) (pq x0 mul one inv n d h' p')
    (fun j => G * cnt j (lks (ori n d p))) (fun i => cnt i (lks (ori n d p'))) (rr n d T R) R q U G
    (pq_osc x0 mul one inv n d h G hG p) hq (fun r hr i j hi hj => rr_step n d T R r (hv r hr) i j hi hj)
    (fun j => (mem p j).elim (fun z => Or.inl (by show G * cnt j (lks (ori n d p)) = 0; rw [z]; exact Nat.mul_zero G))
      (fun m => Or.inr ⟨Nat.le_trans (Nat.mul_le_mul (Nat.le_refl G) (cnt_nd j _ (nd_ori n d p hp))) (Nat.le_of_eq (Nat.mul_one G)), rr_far n d T R p hp far j m⟩))
    (fun i hi s b => pq_upd x0 mul one inv n d h' p' i hi s b)
    (fun i => (mem p' i).elim Or.inl (fun m => Or.inr (rr_near n d T R p' hp' near i m))) hw hU
  have k4 : sg (fun i => cnt i (lks (ori n d p'))) (N + 1) ≤ 4 := cnt_sum (N + 1) (lks (ori n d p'))
  have e3 : sum natS (fun t => wt x0 mul one inv φ t (oris n d ps) * pq x0 mul one inv n d h' p' t * pq x0 mul one inv n d h p t) (cfg l (N + 1))
      = av x0 mul one inv n d φ ps l N (fun t => pq x0 mul one inv n d h' p' t * pq x0 mul one inv n d h p t) :=
    sum_ext natS _ _ (fun t => natS.mul_assoc _ _ _) _
  rw [e3] at t
  have last := Nat.mul_le_mul (Nat.le_refl (ZZ x0 mul one inv n d φ ps l N)) (Nat.mul_le_mul (Nat.le_refl (av x0 mul one inv n d φ ps l N (pq x0 mul one inv n d h' p')))
    (Nat.mul_le_mul (Nat.le_refl U) k4))
  exact ⟨Nat.le_trans t.1 (Nat.add_le_add (Nat.le_refl _) last), Nat.le_trans t.2 (Nat.add_le_add (Nat.le_refl _) last)⟩

end Main

/-- **The conditions in dimension 4.** -/
theorem plq_check : 6 * 3 * (1 * (2 * 100 + 1)) < (100 + 1) * (100 + 1) ∧
    (100 + 1) * (100 + 1) * 1 + 6 * 3 * (1 * (2 * 100 + 1)) * 2 * 4 ≤ (100 + 1) * (100 + 1) * 4 := by decide

end LibDobPlq

#print axioms LibDobPlq.ex_up
#print axioms LibDobPlq.ex_mono1
#print axioms LibDobPlq.ex_small
#print axioms LibDobPlq.mn_mono
#print axioms LibDobPlq.mn_up
#print axioms LibDobPlq.mn_full
#print axioms LibDobPlq.tm_code
#print axioms LibDobPlq.hd_inc
#print axioms LibDobPlq.hd_on
#print axioms LibDobPlq.tm_on
#print axioms LibDobPlq.rr_step
#print axioms LibDobPlq.rr_far
#print axioms LibDobPlq.rr_near
#print axioms LibDobPlq.pq_osc
#print axioms LibDobPlq.pq_upd
#print axioms LibDobPlq.plq_decay
#print axioms LibDobPlq.plq_check
