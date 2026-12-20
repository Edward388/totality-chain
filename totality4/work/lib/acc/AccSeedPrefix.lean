/-
  lib/acc/AccSeedPrefix.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, S2 (b) of window 5): seed counts
  for gates of fan-in below the seed length. A gate with m wires reads only the first m entries of each seed vector
  (dotB x a = dotB x (takeN |x| a)), so counting over seed vectors of length m + d multiplies the count over length m
  by p^(d t). Hence an OR or AND gate with at most n wires is wrong on at most a 1/p^t fraction of the seed tuples
  TupB p n t, and a layered circuit needs only fan-in ≤ n per layer (no padding) for good_major.
    takeN, mapT, dotB_take, anyR_take, orBad_take, andBad_take     prefix invariance
    cntV_take, cntT_take                                           count over longer vectors
    rare_ext, gate_rare_le, layer_rare_le, good_major_le           fan-in ≤ n versions
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGateRare

namespace LibAccSeedPrefix
open LibAccMultilin LibAccFermatInd LibAccRSCount LibAccRSRounds LibAccUnion LibAccGoodSeed LibAccRSFail LibAccSeedMatch LibAccOrRS
  LibAccAndRS LibAccGoodMajor LibAccLayerC LibAccGateI LibAccGatePolL LibAccTopMajC LibAccGateRare

/-- the first m entries (padded by hd/tl). -/
def takeN : Nat → List Nat → List Nat
  | 0, _ => []
  | m + 1, a => hd a :: takeN m (tl a)

def mapT (m : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | a :: as => takeN m a :: mapT m as

theorem takeN_takeN : ∀ (m : Nat) (a : List Nat), takeN m (takeN m a) = takeN m a
  | 0, _ => rfl
  | m + 1, a => by
    show hd a :: takeN m (takeN m (tl a)) = hd a :: takeN m (tl a)
    rw [takeN_takeN m (tl a)]

theorem mapT_mapT (m : Nat) : ∀ s : List (List Nat), mapT m (mapT m s) = mapT m s
  | [] => rfl
  | a :: s => by
    show takeN m (takeN m a) :: mapT m (mapT m s) = takeN m a :: mapT m s
    rw [takeN_takeN, mapT_mapT m s]

theorem dotB_take : ∀ (x : List Bool) (a : List Nat), dotB x a = dotB x (takeN x.length a)
  | [], _ => rfl
  | b :: bs, a => by
    show cond b (hd a) 0 + dotB bs (tl a) = cond b (hd a) 0 + dotB bs (takeN bs.length (tl a))
    rw [← dotB_take bs (tl a)]

theorem anyR_take (p : Nat) (x : List Bool) : ∀ s, anyR p x s = anyR p x (mapT x.length s)
  | [] => rfl
  | a :: s => by
    show (modB p (dotB x a) || anyR p x s) = (modB p (dotB x (takeN x.length a)) || anyR p x (mapT x.length s))
    rw [← dotB_take x a, ← anyR_take p x s]

theorem orBad_take (p : Nat) (x : List Bool) (s : List (List Nat)) : orBad p x s = orBad p x (mapT x.length s) := by
  show ib (anyT x && !anyR p x s) = ib (anyT x && !anyR p x (mapT x.length s))
  rw [← anyR_take]

theorem andBad_take (p : Nat) (b : Nat → Bool) (ys : List Nat) (s : List (List Nat)) :
    andBad p b ys s = andBad p b ys (mapT ys.length s) := by
  show ib (!andT (lB b ys) && !anyR p (lB (nb b) ys) s) = ib (!andT (lB b ys) && !anyR p (lB (nb b) ys) (mapT ys.length s))
  have e := anyR_take p (lB (nb b) ys) s
  rw [len_lB] at e
  rw [e]

/-- Q read through the first m entries: counting over length m + d multiplies by p^d. -/
theorem cntV_take (p d : Nat) : ∀ (m : Nat) (Q : List Nat → Nat),
    cntV p (m + d) (fun a => Q (takeN m a)) = cntV p m Q * p ^ d
  | 0, Q => by
    rw [Nat.zero_add]
    show cntV p d (fun _ => Q []) = Q [] * p ^ d
    rw [cntV_const, Nat.mul_comm]
  | m + 1, Q => by
    rw [Nat.succ_add]
    show sumN p (fun i => cntV p (m + d) (fun as => Q (i :: takeN m as))) =
      sumN p (fun i => cntV p m (fun as => Q (i :: as))) * p ^ d
    rw [sumN_congr _ _ (fun i => cntV_take p d m (fun as => Q (i :: as))) p]
    exact sumN_mul _ _ p

theorem pow_add' (p a : Nat) : ∀ b, p ^ (a + b) = p ^ a * p ^ b
  | 0 => (Nat.mul_one _).symm
  | b + 1 => by
    show p ^ (a + b) * p = p ^ a * (p ^ b * p)
    rw [pow_add' p a b]
    generalize p ^ a = A; generalize p ^ b = B; lib_nat

/-- P reads only the first m entries of every seed vector. -/
def Inv (m : Nat) (P : List (List Nat) → Nat) : Prop := ∀ s, P s = P (mapT m s)

theorem inv_cons (m : Nat) (P : List (List Nat) → Nat) (h : Inv m P) (a : List Nat) : Inv m (fun as => P (a :: as)) :=
  fun as => by
    show P (a :: as) = P (a :: mapT m as)
    rw [h (a :: as), h (a :: mapT m as)]
    show P (takeN m a :: mapT m as) = P (takeN m a :: mapT m (mapT m as))
    rw [mapT_mapT]

theorem cntT_take (p m d : Nat) : ∀ (t : Nat) (P : List (List Nat) → Nat), Inv m P →
    cntT p (m + d) t P = cntT p m t P * p ^ (d * t)
  | 0, P, _ => (Nat.mul_one _).symm
  | t + 1, P, h => by
    show cntV p (m + d) (fun a => cntT p (m + d) t (fun as => P (a :: as))) =
      cntV p m (fun a => cntT p m t (fun as => P (a :: as))) * p ^ (d * t + d)
    have e1 : ∀ a, cntT p (m + d) t (fun as => P (a :: as)) = cntT p m t (fun as => P (takeN m a :: as)) * p ^ (d * t) :=
      fun a => by
        rw [cntT_take p m d t _ (inv_cons m P h a)]
        have e : cntT p m t (fun as => P (a :: as)) = cntT p m t (fun as => P (takeN m a :: as)) :=
          cntT_congr p m t (fun as => by
            show P (a :: as) = P (takeN m a :: as)
            rw [h (a :: as), h (takeN m a :: as)]
            show P (takeN m a :: mapT m as) = P (takeN m (takeN m a) :: mapT m as)
            rw [takeN_takeN])
        rw [e]
    rw [cntV_congr p (m + d) _ _ e1, cntV_mul, cntV_take p d m (fun b => cntT p m t (fun as => P (b :: as))), pow_add']
    generalize cntV p m (fun b => cntT p m t (fun as => P (b :: as))) = X
    generalize p ^ (d * t) = A; generalize p ^ d = B; lib_nat

/-- **Rarity carries over to longer seed vectors.** -/
theorem rare_ext (p m d t : Nat) (P : List (List Nat) → Nat) (h : Inv m P) (hr : p ^ t * cntT p m t P ≤ p ^ (m * t)) :
    p ^ t * cntT p (m + d) t P ≤ p ^ ((m + d) * t) := by
  rw [cntT_take p m d t P h]
  have e : (m + d) * t = m * t + d * t := by lib_nat
  rw [e, pow_add']
  have e2 : p ^ t * (cntT p m t P * p ^ (d * t)) = (p ^ t * cntT p m t P) * p ^ (d * t) := by
    generalize cntT p m t P = C; generalize p ^ (d * t) = A; generalize p ^ t = B; lib_nat
  rw [e2]
  exact Nat.mul_le_mul_right _ hr

/-- OR and AND gates have at most n wires. -/
def FanLe (n : Nat) (g : LG) : Prop :=
  match g.1 with
  | .andK => g.2.length ≤ n
  | .orK => g.2.length ≤ n
  | .passK => True
  | .modK _ _ => True

/-- **One gate of fan-in ≤ n is rarely wrong.** -/
theorem gate_rare_le (k : Nat) (vals : List Bool) (n t : Nat) (g : LG) (hn : FanLe n g) :
    (k + 1) ^ t * cntT (k + 1) n t (gateBad k g vals) ≤ (k + 1) ^ (n * t) := by
  match g with
  | (.andK, ws) =>
    have hn' : ws.length ≤ n := hn
    match Nat.le.dest hn' with
    | ⟨d, hd⟩ =>
      rw [← hd]
      have h := andBad_rare (Nat.succ_pos k) (nthB (wvals vals ws)) (rangeFrom 0 ws.length) t
      rw [len_rangeFrom] at h
      have hi : Inv ws.length (andBad (k + 1) (nthB (wvals vals ws)) (rangeFrom 0 ws.length)) := fun s => by
        have e := andBad_take (k + 1) (nthB (wvals vals ws)) (rangeFrom 0 ws.length) s
        rw [len_rangeFrom] at e; exact e
      exact rare_ext (k + 1) ws.length d t _ hi h
  | (.orK, ws) =>
    have hn' : ws.length ≤ n := hn
    match Nat.le.dest hn' with
    | ⟨d, hd⟩ =>
      rw [← hd]
      have h := orBad_rare (Nat.succ_pos k) (lB (nthB (wvals vals ws)) (rangeFrom 0 ws.length)) t
      rw [len_lB, len_rangeFrom] at h
      have hi : Inv ws.length (orBad (k + 1) (lB (nthB (wvals vals ws)) (rangeFrom 0 ws.length))) := fun s => by
        have e := orBad_take (k + 1) (lB (nthB (wvals vals ws)) (rangeFrom 0 ws.length)) s
        rw [len_lB, len_rangeFrom] at e; exact e
      exact rare_ext (k + 1) ws.length d t _ hi h
  | (.passK, ws) =>
    show (k + 1) ^ t * cntT (k + 1) n t (fun _ => 0) ≤ _
    rw [cntT_zero, Nat.mul_zero]; exact Nat.zero_le _
  | (.modK _ _, ws) =>
    show (k + 1) ^ t * cntT (k + 1) n t (fun _ => 0) ≤ _
    rw [cntT_zero, Nat.mul_zero]; exact Nat.zero_le _

def FanLeL (n : Nat) : List LG → Prop
  | [] => True
  | g :: gs => FanLe n g ∧ FanLeL n gs

theorem layer_rare_le (k : Nat) (vals : List Bool) (n t : Nat) :
    ∀ gs : List LG, FanLeL n gs → AllRare (k + 1) n t (gbadL k vals gs)
  | [], _ => trivial
  | g :: gs, ⟨h1, h2⟩ => ⟨gate_rare_le k vals n t g h1, layer_rare_le k vals n t gs h2⟩

/-- every layer: fan-in ≤ n and 2 L G < (k+1)^t. -/
def FanAllLe (L : Nat) : GL → Prop
  | [] => True
  | (gs, k, n, t) :: Gl => (FanLeL n gs ∧ 2 * L * gs.length < (k + 1) ^ t) ∧ FanAllLe L Gl

theorem rate_lbs_le (v : List Bool) (L : Nat) : ∀ Gl : GL, FanAllLe L Gl → Rate L (lbs v Gl)
  | [], _ => trivial
  | (gs, k, n, t) :: Gl, ⟨⟨hF, hG⟩, h⟩ =>
    ⟨layer_rate (Nat.succ_pos k) n t L _ (layer_rare_le k (valsG v Gl) n t gs hF) (by rw [len_gbadL]; exact hG),
      rate_lbs_le v L Gl h⟩

/-- **S2 (b) for a layered circuit with fan-in ≤ n per layer.** -/
theorem good_major_le (v : List Bool) (Gl : GL) (hF : FanAllLe Gl.length Gl) :
    2 * cntP (lbs v Gl) (badS (lbs v Gl)) < totP (lbs v Gl) := by
  have hR := rate_lbs_le v Gl.length Gl hF
  rw [← len_lbs v Gl] at hR
  exact good_major_gen (lbs v Gl) (pos_lbs v Gl) hR

end LibAccSeedPrefix

#print axioms LibAccSeedPrefix.takeN_takeN
#print axioms LibAccSeedPrefix.mapT_mapT
#print axioms LibAccSeedPrefix.dotB_take
#print axioms LibAccSeedPrefix.anyR_take
#print axioms LibAccSeedPrefix.orBad_take
#print axioms LibAccSeedPrefix.andBad_take
#print axioms LibAccSeedPrefix.cntV_take
#print axioms LibAccSeedPrefix.pow_add'
#print axioms LibAccSeedPrefix.inv_cons
#print axioms LibAccSeedPrefix.cntT_take
#print axioms LibAccSeedPrefix.rare_ext
#print axioms LibAccSeedPrefix.gate_rare_le
#print axioms LibAccSeedPrefix.layer_rare_le
#print axioms LibAccSeedPrefix.rate_lbs_le
#print axioms LibAccSeedPrefix.good_major_le
