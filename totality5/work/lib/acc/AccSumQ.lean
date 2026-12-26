import lib.acc.AccSumMask
import lib.acc.AccKillJunta
/-
  lib/acc/AccSumQ.lean — T46 shared library, P vs NP cell 5' (round 360, wall W58: MOD_q for every q with q ∤ 6).
  AccSumSt, AccSumGrow and AccSumMask with Z_5 replaced by Z_q, q = Q + 1 any modulus with 6 ≢ 0 (mod q) (h6).
  The run bound needs only that the 6-th iterate changes the Z_q part (it6_snd), so every step of the subset sums of
  (v_j, 1) ∈ Z_6^s × Z_q still grows by 7/6 while the projection is injective (sig_grow), and (two_masks): for
  L vectors in Z_6^s with 6^L · 6^s < 7^L there are two masks with equal sums mod 6 and counts different mod q.
    tau, tau_inj, it_tau, it6_fst, it6_snd, run6, nxt, Val, val_tau, grow_step, sig, sig_grow, sig_noninj, evalM,
    sig_mask, nth_eval, snd_eval, two_masks
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSumQ
open LibMod
open LibPoly (Dist)
open LibAccGrowth (memE memE_mem mem_memE it grow len_app2 mem_app_l mem_app_r mem_map2)
open LibAccSumSt (rot mcancel rot_inj hdN tlN addR addR_inj St AllLt addK rot_md addR_addK addK_zero addK_six ex_false PInj)
open LibAccSumGrow (dist_app rot_lt addR_val pinj_sub zeros val_zeros consA cons6 allV len_allV mem_allV)
open LibAccSumMask (nthN sumM cntM allL allL_true allL_false pinjB pair_of nth_addR allLt_nth nth_zeros)

variable (Q : Nat)

theorem qpos : 0 < Q + 1 := Nat.succ_pos Q
/-- translation by (v, 1). -/
def tau (v : List Nat) (q : St) : St := (addR v q.1, rot (Q + 1) 1 q.2)

theorem tau_inj (v : List Nat) : ∀ (q q' : St), tau Q v q = tau Q v q' → q = q'
  | (x, z), (x', z'), e => by
    have e1 := Prod.mk.inj e
    have a : x = x' := addR_inj v x x' e1.1
    have b : z = z' := rot_inj Q 1 z z' e1.2
    rw [a, b]

/-- **Iterates of tau Q on a valid state.** -/
theorem it_tau (v x : List Nat) (z : Nat) (hx : AllLt 6 x) (hz : z < Q + 1) : ∀ k,
    it (tau Q v) k (x, z) = (addK k v x, md (Q + 1) (z + k))
  | 0 => by
    show (x, z) = (addK 0 v x, md (Q + 1) (z + 0))
    rw [addK_zero v x hx, show z + 0 = z from rfl, md_of_lt (qpos Q) hz]
  | k + 1 => by
    show tau Q v (it (tau Q v) k (x, z)) = _
    rw [it_tau v x z hx hz k]
    show (addR v (addK k v x), rot (Q + 1) 1 (md (Q + 1) (z + k))) = _
    rw [addR_addK, rot_md Q]
    rfl

theorem it6_fst (v x : List Nat) (z : Nat) (hx : AllLt 6 x) (hz : z < Q + 1) : (it (tau Q v) 6 (x, z)).1 = x := by
  rw [it_tau Q v x z hx hz 6]
  exact addK_six v x hx

theorem it6_snd (h6 : md (Q + 1) 6 ≠ 0) (v x : List Nat) (z : Nat) (hx : AllLt 6 x) (hz : z < Q + 1) : (it (tau Q v) 6 (x, z)).2 ≠ z := by
  rw [it_tau Q v x z hx hz 6]
  intro e0
  have e : md (Q + 1) (z + 6) = z := e0
  have hr := md_lt (qpos Q) 6
  rw [← md_add_r (qpos Q) z 6] at e
  generalize md (Q + 1) 6 = r at e hr h6
  match Nat.lt_or_ge (z + r) (Q + 1) with
  | .inl l =>
    rw [md_of_lt (qpos Q) l] at e
    exact h6 (LibAccKillJunta.add_cancel r 0 z (by rw [Nat.add_comm r z, Nat.zero_add]; exact e))
  | .inr l =>
    match Nat.le.dest l with
    | ⟨t, ht⟩ =>
      have tl : t < Q + 1 := Nat.lt_of_add_lt_add_left (show Q + 1 + t < Q + 1 + (Q + 1) by
        rw [ht]; exact Nat.add_lt_add hz hr)
      have mu := md_unique tl (show z + r = (Q + 1) * 1 + t by rw [Nat.mul_one]; exact ht.symm)
      rw [mu.1] at e
      rw [e] at ht
      have : r = Q + 1 := LibAccKillJunta.add_cancel r (Q + 1) z (by rw [Nat.add_comm r z]; exact ht.symm)
      exact Nat.lt_irrefl _ (this ▸ hr)

/-- **Runs along tau Q have length ≤ 6 in a projection-injective list of valid states.** -/
theorem run6 (h6 : md (Q + 1) 6 ≠ 0) (v : List Nat) (l : List St) (hp : PInj l) (hv : ∀ a, a ∈ l → AllLt 6 a.1 ∧ a.2 < Q + 1) :
    ∀ a, a ∈ l → ∃ k, k < 6 ∧ memE (it (tau Q v) (k + 1) a) l = false := by
  intro a ha
  cases ex_false (fun k => memE (it (tau Q v) (k + 1) a) l) 6 with
  | inr h => exact h
  | inl h =>
    exfalso
    have m6 : it (tau Q v) 6 a ∈ l := memE_mem _ l (h 5 (by decide))
    have va := hv a ha
    revert m6 va
    cases a with
    | mk x z =>
      intro m6 va
      have e := hp _ _ m6 ha (it6_fst Q v x z va.1 va.2)
      exact it6_snd Q h6 v x z va.1 va.2 (congrArg Prod.snd e)




/-- one step: Σ ++ (τ Σ ∖ Σ). -/
def nxt (v : List Nat) (l : List St) : List St := l ++ LibDist.filt (fun e => !memE e l) (l.map (tau Q v))

theorem dist_nxt (v : List Nat) (l : List St) (hd : Dist l) : Dist (nxt Q v l) := by
  apply dist_app l _ hd (LibDist.dist_filt _ (LibDist.dist_map (tau Q v) l hd (fun x y _ _ e => tau_inj Q v x y e)))
  intro a b ha hb e
  have q := (LibDist.mem_filt hb).2
  rw [e, mem_memE a l ha] at q
  exact absurd q (by decide)

/-- valid state of length s. -/
def Val (s : Nat) (q : St) : Prop := AllLt 6 q.1 ∧ q.1.length = s ∧ q.2 < Q + 1

theorem val_tau (s : Nat) (v : List Nat) (q : St) (h : Val Q s q) : Val Q s (tau Q v q) := by
  have r := addR_val v q.1 h.1
  exact ⟨r.1, r.2.trans h.2.1, rot_lt Q 1 q.2 h.2.2⟩

theorem val_nxt (s : Nat) (v : List Nat) (l : List St) (h : ∀ q, q ∈ l → Val Q s q) : ∀ q, q ∈ nxt Q v l → Val Q s q := by
  intro q hq
  apply dist_app.mem_app_split l _ q hq (h q)
  intro hD
  match LibDist.mem_map' (LibDist.mem_filt hD).1 with
  | ⟨x, hx, e⟩ => rw [e]; exact val_tau Q s v x (h x hx)

theorem len_nxt (v : List Nat) (l : List St) :
    (nxt Q v l).length = l.length + (LibDist.filt (fun e => !memE e l) (l.map (tau Q v))).length := len_app2 _ _

/-- **One step: 7 |Σ| ≤ 6 |Σ'| while the projection is injective.** -/
theorem grow_step (h6 : md (Q + 1) 6 ≠ 0) (s : Nat) (v : List Nat) (l : List St) (hd : Dist l) (hv : ∀ q, q ∈ l → Val Q s q)
    (hp : PInj (nxt Q v l)) : 7 * l.length ≤ 6 * (nxt Q v l).length := by
  have g := grow l hd (tau Q v) (fun x y e => tau_inj Q v x y e) 6
    (run6 Q h6 v l (pinj_sub l _ hp) (fun a ha => ⟨(hv a ha).1, (hv a ha).2.2⟩))
  rw [len_nxt Q]
  generalize (LibDist.filt (fun e => !memE e l) (l.map (tau Q v))).length = D at g ⊢
  generalize l.length = N at g ⊢
  rw [show 7 * N = N + 6 * N by lib_nat, show 6 * (N + D) = 6 * N + 6 * D by lib_nat, Nat.add_comm N (6 * N)]
  exact Nat.add_le_add_left g _

def sig (s : Nat) : List (List Nat) → List St
  | [] => [(zeros s, 0)]
  | v :: vs => nxt Q v (sig s vs)

theorem val_sig (s : Nat) : ∀ vs q, q ∈ sig Q s vs → Val Q s q
  | [], _, .head _ => ⟨(val_zeros s).1, (val_zeros s).2, qpos Q⟩
  | v :: vs, q, h => val_nxt Q s v (sig Q s vs) (val_sig s vs) q h

theorem dist_sig (s : Nat) : ∀ vs, Dist (sig Q s vs)
  | [] => ⟨(fun _ h => nomatch h), trivial⟩
  | v :: vs => dist_nxt Q v (sig Q s vs) (dist_sig s vs)

/-- **7^L ≤ 6^L · |Σ_L| while the projection is injective.** -/
theorem sig_grow (h6 : md (Q + 1) 6 ≠ 0) (s : Nat) : ∀ vs : List (List Nat), PInj (sig Q s vs) → 7 ^ vs.length ≤ 6 ^ vs.length * (sig Q s vs).length
  | [], _ => Nat.le_refl 1
  | v :: vs, hp => by
    have ih := sig_grow h6 s vs (pinj_sub _ _ hp)
    have st := grow_step Q h6 s v (sig Q s vs) (dist_sig Q s vs) (val_sig Q s vs) hp
    show 7 ^ vs.length * 7 ≤ 6 ^ vs.length * 6 * (nxt Q v (sig Q s vs)).length
    generalize (sig Q s vs).length = N at ih st
    generalize (nxt Q v (sig Q s vs)).length = N' at st
    generalize 7 ^ vs.length = P at ih
    generalize 6 ^ vs.length = R at ih
    calc P * 7 ≤ R * N * 7 := Nat.mul_le_mul_right 7 ih
      _ = R * (7 * N) := by lib_nat
      _ ≤ R * (6 * N') := Nat.mul_le_mul_left R st
      _ = R * 6 * N' := by lib_nat

/-- **|Σ| ≤ 6^s while the projection is injective.** -/
theorem len_le_allV (s : Nat) (l : List St) (hd : Dist l) (hv : ∀ q, q ∈ l → Val Q s q) (hp : PInj l) :
    l.length ≤ 6 ^ s := by
  rw [← len_allV s]
  exact LibDist.pigeon (fun q : St => q.1) l (allV s) hd (fun x y hx hy e => hp x y hx hy e)
    (fun x hx => mem_allV s x.1 (hv x hx).1 (hv x hx).2.1)

/-- **If 6^(L+s) < 7^L the projection is not injective on the subset sums.** -/
theorem sig_noninj (h6 : md (Q + 1) 6 ≠ 0) (s : Nat) (vs : List (List Nat)) (h : 6 ^ vs.length * 6 ^ s < 7 ^ vs.length) :
    ¬ PInj (sig Q s vs) := by
  intro hp
  have g := sig_grow Q h6 s vs hp
  have b := len_le_allV Q s (sig Q s vs) (dist_sig Q s vs) (val_sig Q s vs) hp
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans g (Nat.mul_le_mul_left _ b)))




/-- the state of the mask m over the vectors vs. -/
def evalM (s : Nat) : List (List Nat) → List Bool → St
  | [], _ => (zeros s, 0)
  | _ :: vs, [] => evalM s vs []
  | v :: vs, b :: m => cond b (tau Q v (evalM s vs m)) (evalM s vs m)

theorem val_eval (s : Nat) : ∀ (vs : List (List Nat)) (m : List Bool), Val Q s (evalM Q s vs m)
  | [], _ => ⟨(val_zeros s).1, (val_zeros s).2, qpos Q⟩
  | _ :: vs, [] => val_eval s vs []
  | v :: vs, b :: m => by
    show Val Q s (cond b (tau Q v (evalM Q s vs m)) (evalM Q s vs m))
    cases b
    · exact val_eval s vs m
    · exact val_tau Q s v _ (val_eval s vs m)

/-- **Every subset-sum state is the state of a mask.** -/
theorem sig_mask (s : Nat) : ∀ (vs : List (List Nat)) (q : St), q ∈ sig Q s vs →
    ∃ m : List Bool, m.length = vs.length ∧ q = evalM Q s vs m
  | [], _, .head _ => ⟨[], rfl, rfl⟩
  | v :: vs, q, h => by
    apply LibAccSumGrow.dist_app.mem_app_split (sig Q s vs) _ q h
    · intro hq
      match sig_mask s vs q hq with
      | ⟨m, hm, e⟩ => exact ⟨false :: m, by show m.length + 1 = vs.length + 1; rw [hm], e⟩
    · intro hq
      match LibDist.mem_map' (LibDist.mem_filt hq).1 with
      | ⟨q', hq', e⟩ =>
        match sig_mask s vs q' hq' with
        | ⟨m, hm, e'⟩ => exact ⟨true :: m, by show m.length + 1 = vs.length + 1; rw [hm], by rw [e, e']; rfl⟩

/-- **The i-th entry is the mask sum mod 6.** -/
theorem nth_eval (s i : Nat) (hi : i < s) : ∀ (vs : List (List Nat)) (m : List Bool),
    nthN (evalM Q s vs m).1 i = md 6 (sumM i vs m)
  | [], _ => by show nthN (zeros s) i = md 6 0; rw [nth_zeros]; rfl
  | _ :: vs, [] => nth_eval s i hi vs []
  | v :: vs, b :: m => by
    have ih := nth_eval s i hi vs m
    have va := val_eval Q s vs m
    show nthN (cond b (tau Q v (evalM Q s vs m)) (evalM Q s vs m)).1 i = md 6 (cond b (nthN v i) 0 + sumM i vs m)
    cases b
    · show nthN (evalM Q s vs m).1 i = md 6 (0 + sumM i vs m)
      rw [Nat.zero_add, ih]
    · show nthN (addR v (evalM Q s vs m).1) i = md 6 (nthN v i + sumM i vs m)
      rw [nth_addR v _ i va.1 (by rw [va.2.1]; exact hi), ih, md_add_l (by decide : 0 < 6), Nat.add_comm]

/-- **The Z_q part is the count mod 5.** -/
theorem snd_eval (s : Nat) : ∀ (vs : List (List Nat)) (m : List Bool), m.length = vs.length →
    (evalM Q s vs m).2 = md (Q + 1) (cntM m)
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | v :: vs, b :: m, h => by
    have ih := snd_eval s vs m (Nat.succ.inj h)
    show (cond b (tau Q v (evalM Q s vs m)) (evalM Q s vs m)).2 = md (Q + 1) (cond b 1 0 + cntM m)
    cases b
    · show (evalM Q s vs m).2 = md (Q + 1) (0 + cntM m)
      rw [Nat.zero_add, ih]
    · show rot (Q + 1) 1 (evalM Q s vs m).2 = md (Q + 1) (1 + cntM m)
      rw [ih, LibAccSumSt.rot_md Q]
      show md (Q + 1) (cntM m + 1) = md (Q + 1) (1 + cntM m)
      rw [Nat.add_comm (cntM m) 1]

/-- **Two masks with equal sums mod 6 in every coordinate and counts different mod 5.** -/
theorem two_masks (h6 : md (Q + 1) 6 ≠ 0) (s : Nat) (vs : List (List Nat)) (h : 6 ^ vs.length * 6 ^ s < 7 ^ vs.length) :
    ∃ m1 m2 : List Bool, m1.length = vs.length ∧ m2.length = vs.length ∧
      (∀ i, i < s → md 6 (sumM i vs m1) = md 6 (sumM i vs m2)) ∧ md (Q + 1) (cntM m1) ≠ md (Q + 1) (cntM m2) := by
  match pair_of (sig Q s vs) (sig_noninj Q h6 s vs h) with
  | ⟨a, b, ha, hb, e1, ne⟩ =>
    match sig_mask Q s vs a ha, sig_mask Q s vs b hb with
    | ⟨m1, l1, ea⟩, ⟨m2, l2, eb⟩ =>
      refine ⟨m1, m2, l1, l2, fun i hi => ?_, fun e => ne ?_⟩
      · rw [← nth_eval Q s i hi vs m1, ← nth_eval Q s i hi vs m2, ← ea, ← eb, e1]
      · have z1 : a.2 = md (Q + 1) (cntM m1) := (congrArg Prod.snd ea).trans (snd_eval Q s vs m1 l1)
        have z2 : b.2 = md (Q + 1) (cntM m2) := (congrArg Prod.snd eb).trans (snd_eval Q s vs m2 l2)
        exact Prod.ext e1 (z1.trans (e.trans z2.symm))


end LibAccSumQ

#print axioms LibAccSumQ.qpos
#print axioms LibAccSumQ.tau_inj
#print axioms LibAccSumQ.it_tau
#print axioms LibAccSumQ.it6_fst
#print axioms LibAccSumQ.it6_snd
#print axioms LibAccSumQ.run6
#print axioms LibAccSumQ.dist_nxt
#print axioms LibAccSumQ.val_tau
#print axioms LibAccSumQ.val_nxt
#print axioms LibAccSumQ.len_nxt
#print axioms LibAccSumQ.grow_step
#print axioms LibAccSumQ.val_sig
#print axioms LibAccSumQ.dist_sig
#print axioms LibAccSumQ.sig_grow
#print axioms LibAccSumQ.len_le_allV
#print axioms LibAccSumQ.sig_noninj
#print axioms LibAccSumQ.val_eval
#print axioms LibAccSumQ.sig_mask
#print axioms LibAccSumQ.nth_eval
#print axioms LibAccSumQ.snd_eval
#print axioms LibAccSumQ.two_masks
