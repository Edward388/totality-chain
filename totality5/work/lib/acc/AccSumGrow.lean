import lib.acc.AccSumSt
/-
  lib/acc/AccSumGrow.lean — T46 shared library, P vs NP cell 5' (round 352, wall W58: linear D5, piece G2b).
  The subset-sum lists Σ of the elements (v_j, 1) of Z_6^s × Z_5: sig [] = [(0^s, 0)], sig (v :: vs) =
  Σ ++ (τ_v Σ ∖ Σ). They stay duplicate-free and valid (dist_nxt, val_nxt, len_nxt). While the projection to the
  vector part is injective, each step multiplies the size by ≥ 7/6 (AccGrowth.grow with AccSumSt.run6:
  7 |Σ| ≤ 6 |Σ'|), and the size is ≤ 6^s (all vectors, allV, pigeon). Hence (sig_noninj) if 6^(L+s) < 7^L for
  L vectors of length s, the projection is not injective on Σ: two subset sums with equal Z_6^s part and different
  Z_5 part.
    dist_app, nxt, dist_nxt, Val, val_tau, val_nxt, len_nxt, pinj_sub, grow_step, zeros, sig, val_sig, dist_sig,
    sig_grow, consA, cons6, allV, len_allV, mem_allV, len_le_allV, sig_noninj
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccSumGrow
open LibMod
open LibPoly (Dist)
open LibAccGrowth (memE memE_mem mem_memE it grow len_app2 mem_app_l mem_app_r mem_map2)
open LibAccSumSt (rot hdN tlN addR tau tau_inj AllLt St PInj run6)

theorem dist_app {A : Type} : ∀ (l D : List A), Dist l → Dist D → (∀ a b, a ∈ l → b ∈ D → b ≠ a) → Dist (l ++ D)
  | [], _, _, hD, _ => hD
  | a :: l, D, hl, hD, h => by
    refine ⟨fun b hb => ?_, dist_app l D hl.2 hD (fun x y hx hy => h x y (List.Mem.tail a hx) hy)⟩
    exact mem_app_split l D b hb (fun q => hl.1 b q) (fun q => h a b (List.Mem.head l) q)
where
  mem_app_split : ∀ (l D : List A) (b : A), b ∈ l ++ D → ∀ {P : Prop}, (b ∈ l → P) → (b ∈ D → P) → P
    | [], _, _, hb, _, _, k2 => k2 hb
    | _ :: _, _, _, .head _, _, k1, _ => k1 (List.Mem.head _)
    | c :: l, D, b, .tail _ hb, _, k1, k2 => mem_app_split l D b hb (fun q => k1 (List.Mem.tail c q)) k2

/-- one step: Σ ++ (τ Σ ∖ Σ). -/
def nxt (v : List Nat) (l : List St) : List St := l ++ LibDist.filt (fun e => !memE e l) (l.map (tau v))

theorem dist_nxt (v : List Nat) (l : List St) (hd : Dist l) : Dist (nxt v l) := by
  apply dist_app l _ hd (LibDist.dist_filt _ (LibDist.dist_map (tau v) l hd (fun x y _ _ e => tau_inj v x y e)))
  intro a b ha hb e
  have q := (LibDist.mem_filt hb).2
  rw [e, mem_memE a l ha] at q
  exact absurd q (by decide)

/-- valid state of length s. -/
def Val (s : Nat) (q : St) : Prop := AllLt 6 q.1 ∧ q.1.length = s ∧ q.2 < 5

theorem rot_lt (k b a : Nat) (h : a < k + 1) : rot (k + 1) b a < k + 1 := by
  unfold rot
  rw [Nat.ble_eq_true_of_le h]
  exact md_lt (Nat.succ_pos k) _

theorem addR_val : ∀ (v x : List Nat), AllLt 6 x → AllLt 6 (addR v x) ∧ (addR v x).length = x.length
  | _, [], _ => ⟨trivial, rfl⟩
  | v, a :: x, h => by
    have r := addR_val (tlN v) x h.2
    exact ⟨⟨rot_lt 5 (hdN v) a h.1, r.1⟩, by show (addR (tlN v) x).length + 1 = x.length + 1; rw [r.2]⟩

theorem val_tau (s : Nat) (v : List Nat) (q : St) (h : Val s q) : Val s (tau v q) := by
  have r := addR_val v q.1 h.1
  exact ⟨r.1, r.2.trans h.2.1, rot_lt 4 1 q.2 h.2.2⟩

theorem val_nxt (s : Nat) (v : List Nat) (l : List St) (h : ∀ q, q ∈ l → Val s q) : ∀ q, q ∈ nxt v l → Val s q := by
  intro q hq
  apply dist_app.mem_app_split l _ q hq (h q)
  intro hD
  match LibDist.mem_map' (LibDist.mem_filt hD).1 with
  | ⟨x, hx, e⟩ => rw [e]; exact val_tau s v x (h x hx)

theorem len_nxt (v : List Nat) (l : List St) :
    (nxt v l).length = l.length + (LibDist.filt (fun e => !memE e l) (l.map (tau v))).length := len_app2 _ _

theorem pinj_sub (l D : List St) (h : PInj (l ++ D)) : PInj l :=
  fun a b ha hb e => h a b (mem_app_l a l D ha) (mem_app_l b l D hb) e

/-- **One step: 7 |Σ| ≤ 6 |Σ'| while the projection is injective.** -/
theorem grow_step (s : Nat) (v : List Nat) (l : List St) (hd : Dist l) (hv : ∀ q, q ∈ l → Val s q)
    (hp : PInj (nxt v l)) : 7 * l.length ≤ 6 * (nxt v l).length := by
  have g := grow l hd (tau v) (fun x y e => tau_inj v x y e) 6
    (run6 v l (pinj_sub l _ hp) (fun a ha => ⟨(hv a ha).1, (hv a ha).2.2⟩))
  rw [len_nxt]
  generalize (LibDist.filt (fun e => !memE e l) (l.map (tau v))).length = D at g ⊢
  generalize l.length = N at g ⊢
  rw [show 7 * N = N + 6 * N by lib_nat, show 6 * (N + D) = 6 * N + 6 * D by lib_nat, Nat.add_comm N (6 * N)]
  exact Nat.add_le_add_left g _

def zeros : Nat → List Nat
  | 0 => []
  | s + 1 => 0 :: zeros s

def sig (s : Nat) : List (List Nat) → List St
  | [] => [(zeros s, 0)]
  | v :: vs => nxt v (sig s vs)

theorem val_zeros : ∀ s, AllLt 6 (zeros s) ∧ (zeros s).length = s
  | 0 => ⟨trivial, rfl⟩
  | s + 1 => ⟨⟨by decide, (val_zeros s).1⟩, by show (zeros s).length + 1 = s + 1; rw [(val_zeros s).2]⟩

theorem val_sig (s : Nat) : ∀ vs q, q ∈ sig s vs → Val s q
  | [], _, .head _ => ⟨(val_zeros s).1, (val_zeros s).2, Nat.succ_pos 4⟩
  | v :: vs, q, h => val_nxt s v (sig s vs) (val_sig s vs) q h

theorem dist_sig (s : Nat) : ∀ vs, Dist (sig s vs)
  | [] => ⟨(fun _ h => nomatch h), trivial⟩
  | v :: vs => dist_nxt v (sig s vs) (dist_sig s vs)

/-- **7^L ≤ 6^L · |Σ_L| while the projection is injective.** -/
theorem sig_grow (s : Nat) : ∀ vs : List (List Nat), PInj (sig s vs) → 7 ^ vs.length ≤ 6 ^ vs.length * (sig s vs).length
  | [], _ => Nat.le_refl 1
  | v :: vs, hp => by
    have ih := sig_grow s vs (pinj_sub _ _ hp)
    have st := grow_step s v (sig s vs) (dist_sig s vs) (val_sig s vs) hp
    show 7 ^ vs.length * 7 ≤ 6 ^ vs.length * 6 * (nxt v (sig s vs)).length
    generalize (sig s vs).length = N at ih st
    generalize (nxt v (sig s vs)).length = N' at st
    generalize 7 ^ vs.length = P at ih
    generalize 6 ^ vs.length = Q at ih
    calc P * 7 ≤ Q * N * 7 := Nat.mul_le_mul_right 7 ih
      _ = Q * (7 * N) := by lib_nat
      _ ≤ Q * (6 * N') := Nat.mul_le_mul_left Q st
      _ = Q * 6 * N' := by lib_nat

def consA (a : Nat) (L : List (List Nat)) : List (List Nat) := L.map (fun x => a :: x)

def cons6 (L : List (List Nat)) : List (List Nat) :=
  consA 0 L ++ (consA 1 L ++ (consA 2 L ++ (consA 3 L ++ (consA 4 L ++ consA 5 L))))

def allV : Nat → List (List Nat)
  | 0 => [[]]
  | s + 1 => cons6 (allV s)

theorem len_allV : ∀ s, (allV s).length = 6 ^ s
  | 0 => rfl
  | s + 1 => by
    show (cons6 (allV s)).length = 6 ^ s * 6
    unfold cons6 consA
    rw [len_app2, len_app2, len_app2, len_app2, len_app2, LibDist.len_map'', LibDist.len_map'', LibDist.len_map'',
      LibDist.len_map'', LibDist.len_map'', LibDist.len_map'', len_allV s]
    lib_nat

theorem mem_allV : ∀ (s : Nat) (x : List Nat), AllLt 6 x → x.length = s → x ∈ allV s
  | 0, [], _, _ => List.Mem.head _
  | 0, _ :: _, _, h => nomatch h
  | s + 1, [], _, h => nomatch h
  | s + 1, a :: x, hx, hl => by
    have m := mem_allV s x hx.2 (Nat.succ.inj hl)
    show a :: x ∈ cons6 (allV s)
    unfold cons6 consA
    match a, hx.1 with
    | 0, _ => exact mem_app_l _ _ _ (mem_map2 _ x _ m)
    | 1, _ => exact mem_app_r _ _ _ (mem_app_l _ _ _ (mem_map2 _ x _ m))
    | 2, _ => exact mem_app_r _ _ _ (mem_app_r _ _ _ (mem_app_l _ _ _ (mem_map2 _ x _ m)))
    | 3, _ => exact mem_app_r _ _ _ (mem_app_r _ _ _ (mem_app_r _ _ _ (mem_app_l _ _ _ (mem_map2 _ x _ m))))
    | 4, _ => exact mem_app_r _ _ _ (mem_app_r _ _ _ (mem_app_r _ _ _ (mem_app_r _ _ _ (mem_app_l _ _ _ (mem_map2 _ x _ m)))))
    | 5, _ => exact mem_app_r _ _ _ (mem_app_r _ _ _ (mem_app_r _ _ _ (mem_app_r _ _ _ (mem_app_r _ _ _ (mem_map2 _ x _ m)))))
    | k + 6, h => exact absurd h (fun q => Nat.not_lt_zero k (Nat.lt_of_add_lt_add_right (show k + 6 < 0 + 6 from q)))

/-- **|Σ| ≤ 6^s while the projection is injective.** -/
theorem len_le_allV (s : Nat) (l : List St) (hd : Dist l) (hv : ∀ q, q ∈ l → Val s q) (hp : PInj l) :
    l.length ≤ 6 ^ s := by
  rw [← len_allV s]
  exact LibDist.pigeon (fun q : St => q.1) l (allV s) hd (fun x y hx hy e => hp x y hx hy e)
    (fun x hx => mem_allV s x.1 (hv x hx).1 (hv x hx).2.1)

/-- **If 6^(L+s) < 7^L the projection is not injective on the subset sums.** -/
theorem sig_noninj (s : Nat) (vs : List (List Nat)) (h : 6 ^ vs.length * 6 ^ s < 7 ^ vs.length) :
    ¬ PInj (sig s vs) := by
  intro hp
  have g := sig_grow s vs hp
  have b := len_le_allV s (sig s vs) (dist_sig s vs) (val_sig s vs) hp
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_trans g (Nat.mul_le_mul_left _ b)))

end LibAccSumGrow

#print axioms LibAccSumGrow.dist_app
#print axioms LibAccSumGrow.dist_nxt
#print axioms LibAccSumGrow.rot_lt
#print axioms LibAccSumGrow.addR_val
#print axioms LibAccSumGrow.val_tau
#print axioms LibAccSumGrow.val_nxt
#print axioms LibAccSumGrow.len_nxt
#print axioms LibAccSumGrow.pinj_sub
#print axioms LibAccSumGrow.grow_step
#print axioms LibAccSumGrow.val_zeros
#print axioms LibAccSumGrow.val_sig
#print axioms LibAccSumGrow.dist_sig
#print axioms LibAccSumGrow.sig_grow
#print axioms LibAccSumGrow.len_allV
#print axioms LibAccSumGrow.mem_allV
#print axioms LibAccSumGrow.len_le_allV
#print axioms LibAccSumGrow.sig_noninj
