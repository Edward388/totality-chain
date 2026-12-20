/-
  lib/acc/AccSymClosedP.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, B3 for ACC0[p] in closed form):
  an ACC0[p] formula as one SYM gate over AND gates of quasi-polynomial size, with all choices made inside. For a
  formula f on n inputs whose MOD gates all use moduli p^e (certificate CertP [k] fac, p = k + 1 prime), of depth
  at most d, fan-in, size and n at most B and gate exponents at most E, there are an AND list L and a function F with
      evA x f = F (#true ANDs of L at x) for every x,
      every AND of L has fan-in ≤ A^K and |L| < 2^(A^K),  A = C · depth B,  K = 8 · 9^d + 21,
  C = 64 (k + 2)(dE k E + 1)(d + 1)(depth (12 (d + 1)) + 1)(depth (8 (k + 1)) + 1)   (acc_sym_closed_p).
  The field GF(p^(e+1)) with e + 1 = depth (4B), the rounds t and the amplification j are chosen as in
  AccClosedField; the bounds are AccClosedBound.closed_bound.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccClosedBound
import lib.acc.AccSymSizeP

namespace LibAccSymClosedP
open DetChain LibRing LibPoly LibDist LibInt LibMod LibZp LibAccMultilin LibAccModAmp LibAccBMod LibAccEvalI
  LibAccGateI LibAccNormI LibAccSubstI LibAccFoldStep LibAccFoldI LibAccAmpDepth LibAccLayerC LibAccWirePol
  LibAccGatePolL LibAccDegI LibAccGateDeg LibAccDepthSeed LibAccDepthBd LibAccDepth2 LibAccDNBound
  Found.Pnp815 LibAccRSCount LibAccGoodSeed LibAccGoodMajor LibAccTopMaj LibAccTopMajS LibAccTimedSlots LibAccPrimeList
  LibAccToLC LibAccToLCShape LibAccCertPos LibAccTopMajC LibAccGateRare LibAccSeedPrefix LibAccToLCGL LibAccLayerDeg
  LibAccLayerNorm LibAccLayerNormP LibAccMajFinal LibAccFold2 LibAccSmallBias LibAccFqRounds LibAccFqCirc LibAccMajShort
  LibAccFqShape LibAccSymShort LibAccShortSize LibAccShortBits LibAccShortGL LibAccPolAnd LibAccTopSum LibAccTopOne
  LibAccB3Cube LibAccSymSizeP LibAccClosedArith LibAccClosedField LibAccClosedBound LibAccFqData LibKumTower
  LibAccUnionL LibAccFqLayer

theorem cnt_len {A : Type} : ∀ l : List A, sumS (fun _ => 1) l = l.length
  | [] => rfl
  | _ :: l => by show 1 + sumS (fun _ => 1) l = l.length + 1; rw [cnt_len l, Nat.add_comm]

theorem cnt_prodL {A B : Type} (xs : List A) (ys : List B) :
    sumS (fun _ => 1) (prodL xs ys) = xs.length * ys.length := by
  show sumS (fun _ => 1) (bindL (fun x => mapL (fun y => (x, y)) ys) xs) = _
  rw [sumS_bind]
  have e : ∀ x : A, sumS (fun _ => 1) (mapL (fun y => (x, y)) ys) = ys.length := fun x => by
    rw [sumS_map]; exact cnt_len ys
  rw [sumS_congr e, sumS_const, cnt_len]

theorem dE_mono (k : Nat) {i j : Nat} (h : i ≤ j) : dE k i ≤ dE k j :=
  match Nat.le.dest h with
  | ⟨d, hd⟩ => by rw [← hd]; exact go i d
where
  go (i : Nat) : ∀ d, dE k i ≤ dE k (i + d)
    | 0 => Nat.le_refl _
    | d + 1 => Nat.le_trans (go i d) (Nat.le_add_right _ _)

theorem cC_mono (k d : Nat) {E E' : Nat} (h : E ≤ E') : cC k E d ≤ cC k E' d := by
  unfold cC
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (dE_mono k h) 1))))

theorem len_app'' {A : Type} : ∀ l m : List A, (l ++ m).length = l.length + m.length
  | [], m => (Nat.zero_add _).symm
  | _ :: l, m => by show (l ++ m).length + 1 = l.length + 1 + m.length; rw [len_app'' l m]; lib_nat

theorem len_toSlots (n R : Nat) (ps : List Nat) (fac : Nat → List (Nat × Nat)) (f : AF) :
    (toSlots n R ps fac f).length = n + (compF R ps fac f n).1.length := by
  show (varSlots n ++ (compF R ps fac f n).1).length = _
  rw [len_app'', len_varSlots]

theorem mul_assoc' (a b c : Nat) : a * (b * c) = a * b * c := by lib_nat

theorem lt_one_k (k : Nat) : ∀ i, i < 1 → nthD [k] i = k
  | 0, _ => rfl
  | i + 1, h => absurd (Nat.lt_of_succ_lt_succ h) (Nat.not_lt_zero i)

/-- **An ACC0[p] formula as one SYM gate over AND gates, closed form.** -/
theorem acc_sym_closed_p (n : Nat) (fac : Nat → List (Nat × Nat)) (f : AF) (k B d E : Nat)
    (hv : VarsOK n f) (hcf : ModsOK (CertP [k] fac) f) (hk1 : 1 ≤ k) (hp : Prime1 k)
    (hB : fanA f ≤ B) (hB1 : 1 ≤ B) (hn : n ≤ B) (hsz : szA f ≤ B) (hd : dpA f ≤ d) (hE : maxEF fac f ≤ E) :
    ∃ L : List (List Nat), ∃ F : Nat → Bool,
      (∀ x, evA x f = F (cntA (nthB (varL n x)) L)) ∧
      FanL ((cC k E d * depth B) ^ kK d) L ∧ lenL L < 2 ^ ((cC k E d * depth B) ^ kK d) := by
  have hf0 : 1 ≤ depth (4 * B) := depth_pos (Nat.le_trans hB1 (Nat.le_trans (Nat.le_of_eq (Nat.one_mul B).symm)
    (Nat.mul_le_mul_right B (by decide : 1 ≤ 4))))
  obtain ⟨e, he⟩ : ∃ e, e + 1 = depth (4 * B) :=
    match Nat.le.dest hf0 with
    | ⟨e, h⟩ => ⟨e, (Nat.add_comm e 1).trans h⟩
  obtain ⟨T, G, hp1, hsz'⟩ := ff_any k hk1 hp (e + 1) (Nat.le_add_left 1 e)
  letI : DecidableEq T := G.dec
  have hc : castN G.K (k + 1) = G.K.zero := by rw [← hp1]; exact G.hch
  have hF : ∀ a : T, pw G.K a ((k + 1) ^ (e + 1)) = a := by
    have h := fq_hF G e (by rw [hp1]; exact hsz')
    rw [hp1] at h; exact h
  have hlen : G.els.length = (k + 1) ^ (e + 1) := by rw [fq_len]; exact hsz'
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 :=
    match Nat.le.dest hk1 with
    | ⟨k', h⟩ => ⟨k', (h.symm.trans (Nat.add_comm 1 k'))⟩
  -- the slots
  have hS : (toSlots n 1 [k] fac f).length ≤ 3 * B := by
    rw [len_toSlots]
    have hw := width_F 1 [k] fac f n (mods_mono _ _ (certP_pieces [k] fac 1 (Nat.le_refl 1)) f hcf)
    have h2 : (compF 1 [k] fac f n).1.length ≤ 2 * B := Nat.le_trans hw (Nat.mul_le_mul_left 2 hsz)
    exact Nat.le_trans (Nat.add_le_add hn h2) (Nat.le_of_eq (by lib_nat))
  have hG : (1 + 1) * dpA f ≤ 2 * d := Nat.mul_le_mul_left 2 hd
  -- the rounds
  have h4B : 4 * B ≤ (k + 1) ^ (e + 1) := by
    have h1 := depth_spec (4 * B)
    rw [← he] at h1
    exact Nat.le_trans (Nat.le_of_lt h1) (pow_le (Nat.succ_le_succ hk1) (e + 1))
  have h4 : 4 * (B * G.els.length + G.els.length * (k + 1) ^ e) ≤ 3 * (G.els.length * G.els.length) := by
    rw [hlen]; exact fw_bound (k + 1) e B (Nat.succ_le_succ hk1) h4B
  have hNN : 1 ≤ G.els.length * G.els.length := by
    rw [hlen]; exact Nat.mul_le_mul (LibAccClosedArith.one_le_pow (Nat.le_add_left 1 k) _) (LibAccClosedArith.one_le_pow (Nat.le_add_left 1 k) _)
  have htc := t_choice (2 * ((1 + 1) * dpA f) * (toSlots n 1 [k] fac f).length)
    (B * G.els.length + G.els.length * (k + 1) ^ e) _ h4 hNN
  generalize ht : 3 * depth (2 * ((1 + 1) * dpA f) * (toSlots n 1 [k] fac f).length) = t at htc
  have hmaj : 2 * ((1 + 1) * dpA f) * ((toSlots n 1 [k] fac f).length * (B * G.els.length + G.els.length * (k + 1) ^ e) ^ t) <
      sumS (fun _ => 1) (tupL (prodL G.els G.els) t) := by
    rw [len_tup, cnt_prodL]
    refine Nat.lt_of_le_of_lt (Nat.le_of_eq ?_) htc
    generalize (B * G.els.length + G.els.length * (k + 1) ^ e) ^ t = w
    generalize (toSlots n 1 [k] fac f).length = s
    generalize (1 + 1) * dpA f = g
    lib_nat
  -- the amplification
  have hSd : lenS (tupL (tupL (prodL G.els G.els) t) ((1 + 1) * dpA f)) =
      (((k + 1) ^ (e + 1) * (k + 1) ^ (e + 1)) ^ t) ^ ((1 + 1) * dpA f) := by
    rw [lenS_sum, len_tup, len_tup, cnt_prodL, hlen]
  have hQ := (j_choice (k + 1) (lenS (tupL (tupL (prodL G.els G.els) t) ((1 + 1) * dpA f))) (Nat.succ_le_succ hk1)).1
  have main := acc_sym_short_p G.K k n 1 [k] fac f B t (Nat.le_refl 1) hv hcf hk1 hp (lt_one_k k) hB hB1 hB1 hc
    G.nozd G.one_ne k' hk' e hF G.els G.dist _ (Nat.le_add_right _ _) hmaj _ hQ
  have cb := closed_bound k (maxEF fac f) d B (toSlots n 1 [k] fac f).length ((1 + 1) * dpA f) e hk1 hB1 hS hG he
  rw [ht, ← hSd] at cb
  have hA : (cC k (maxEF fac f) d * depth B) ^ kK d ≤ (cC k E d * depth B) ^ kK d :=
    pow_le (Nat.mul_le_mul_right _ (cC_mono k d hE)) _
  refine ⟨_, fun c => xb (majZ (lenS (tupL (tupL (prodL G.els G.els) t) ((1 + 1) * dpA f)))
    (bmod (sqNat (k + 1) (depth (depth (2 * lenS (tupL (tupL (prodL G.els G.els) t) ((1 + 1) * dpA f))))))
      (Int.ofNat c))) (compF 1 [k] fac f n).2.2, fun x => (main x).1, ?_, ?_⟩
  · exact fan_mono (Nat.le_trans (Nat.le_of_eq (mul_assoc' _ _ _)) (Nat.le_trans cb.1 hA)) _ (main (fun _ => false)).2.1
  · exact Nat.lt_of_lt_of_le (main (fun _ => false)).2.2 (pw_le_r (Nat.le_succ 1) (Nat.le_trans cb.2 hA))

end LibAccSymClosedP

#print axioms LibAccSymClosedP.cnt_len
#print axioms LibAccSymClosedP.cnt_prodL
#print axioms LibAccSymClosedP.dE_mono
#print axioms LibAccSymClosedP.cC_mono
#print axioms LibAccSymClosedP.len_app''
#print axioms LibAccSymClosedP.len_toSlots
#print axioms LibAccSymClosedP.mul_assoc'
#print axioms LibAccSymClosedP.lt_one_k
#print axioms LibAccSymClosedP.acc_sym_closed_p
