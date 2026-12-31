/-
  lib/acc/AccGTRestr.lean — T46 shared library, P vs NP cell 5' (round 1654, MixLB route (g3), step 5): restrictions.
  Fix every input outside the kept positions idx 0, …, idx (n-1) (distinct, below N) to 0, and feed y into the kept
  ones: xr idx n y. Linear forms restrict to linear forms (linF_xr: a · xr idx n y = (a ∘ idx) · y), so gate families
  with a uniform representation over N inputs keep it over n inputs (rep_restrict), and the count of ones is
  preserved (cnt_xr), so a circuit for MOD_r on N inputs gives one for MOD_r on n inputs. This is the deterministic
  restriction step of Grolmusz–Tardos Theorem 3.13. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccGTMixH
import lib.Mobius

namespace LibAccGTRestr
open LibMod LibAccGTClust LibAccGTGlue LibAccGTLayer
open LibMobius (beq_ne)

/-- x with position p set to b. -/
def upd (x : Nat → Bool) (p : Nat) (b : Bool) : Nat → Bool := fun v => cond (Nat.beq v p) b (x v)

theorem linF_upd_low (a : Nat → Nat) (x : Nat → Bool) (p : Nat) (b : Bool) : ∀ N, N ≤ p →
    linF a (upd x p b) N = linF a x N
  | 0, _ => rfl
  | N + 1, h => by
    show linF a (upd x p b) N + a N * bv (cond (Nat.beq N p) b (x N)) = linF a x N + a N * bv (x N)
    rw [linF_upd_low a x p b N (Nat.le_of_succ_le h), beq_ne (Nat.ne_of_lt h)]
    rfl

theorem linF_upd (a : Nat → Nat) (x : Nat → Bool) (p : Nat) (b : Bool) (hx : x p = false) : ∀ N, p < N →
    linF a (upd x p b) N = linF a x N + a p * bv b
  | 0, h => absurd h (Nat.not_lt_zero p)
  | N + 1, h => by
    show linF a (upd x p b) N + a N * bv (cond (Nat.beq N p) b (x N)) = linF a x N + a N * bv (x N) + a p * bv b
    cases LibAccGTExp.ltCases p N with
    | inl hl =>
      rw [linF_upd a x p b hx N hl, beq_ne (Nat.ne_of_gt hl)]
      show linF a x N + a p * bv b + a N * bv (x N) = linF a x N + a N * bv (x N) + a p * bv b
      generalize linF a x N = A
      generalize a p * bv b = B
      generalize a N * bv (x N) = C
      rw [Nat.add_assoc, Nat.add_comm B C, ← Nat.add_assoc]
    | inr hg =>
      have e : p = N := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst e
      rw [linF_upd_low a x p b p (Nat.le_refl p), LibMod.beq_self p, hx]
      show linF a x p + a p * bv b = linF a x p + a p * 0 + a p * bv b
      rw [Nat.mul_zero, Nat.add_zero]

/-- the restricted input: kept positions idx 0, …, idx (n-1) carry y, the rest are 0. -/
def xr (idx : Nat → Nat) : Nat → (Nat → Bool) → Nat → Bool
  | 0, _ => fun _ => false
  | n + 1, y => upd (xr idx n y) (idx n) (y n)

theorem xr_off (idx : Nat → Nat) (y : Nat → Bool) (p : Nat) : ∀ n, (∀ i, i < n → idx i ≠ p) → xr idx n y p = false
  | 0, _ => rfl
  | n + 1, h => by
    show cond (Nat.beq p (idx n)) (y n) (xr idx n y p) = false
    rw [beq_ne (fun e => h n (Nat.lt_succ_self n) e.symm)]
    exact xr_off idx y p n (fun i hi => h i (Nat.lt_succ_of_lt hi))

/-- **linear forms restrict to linear forms.** -/
theorem linF_xr (a : Nat → Nat) (idx : Nat → Nat) (y : Nat → Bool) (N : Nat) : ∀ n,
    (∀ i j, i < n → j < n → idx i = idx j → i = j) → (∀ i, i < n → idx i < N) →
    linF a (xr idx n y) N = linF (fun i => a (idx i)) y n
  | 0, _, _ => linF_zeroX a N
  | n + 1, hi, hN => by
    show linF a (upd (xr idx n y) (idx n) (y n)) N = linF (fun i => a (idx i)) y n + a (idx n) * bv (y n)
    rw [linF_upd a (xr idx n y) (idx n) (y n)
        (xr_off idx y (idx n) n (fun i h e => Nat.ne_of_lt h (hi i n (Nat.lt_succ_of_lt h) (Nat.lt_succ_self n) e)))
        N (hN n (Nat.lt_succ_self n)),
      linF_xr a idx y N n (fun i j h1 h2 e => hi i j (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) e)
        (fun i h => hN i (Nat.lt_succ_of_lt h))]
where
  linF_zeroX (a : Nat → Nat) : ∀ N, linF a (fun _ => false) N = 0
    | 0 => rfl
    | N + 1 => by
      show linF a (fun _ => false) N + a N * 0 = 0
      rw [linF_zeroX a N, Nat.mul_zero]

theorem resL_xr (a : Nat → Nat → Nat) (m N t i : Nat) (idx : Nat → Nat) (y : Nat → Bool) (n : Nat)
    (hi : ∀ i j, i < n → j < n → idx i = idx j → i = j) (hN : ∀ i, i < n → idx i < N) : ∀ jj,
    resL a m N t i (xr idx n y) jj = resL (fun u v => a u (idx v)) m n t i y jj
  | 0 => rfl
  | jj + 1 => by
    show md m (linF (a (i * t + jj)) (xr idx n y) N) :: resL a m N t i (xr idx n y) jj =
      md m (linF (fun v => a (i * t + jj) (idx v)) y n) :: resL (fun u v => a u (idx v)) m n t i y jj
    rw [linF_xr (a (i * t + jj)) idx y N n hi hN, resL_xr a m N t i idx y n hi hN jj]

theorem sumG_xr (g : Nat → List Nat → Int) (a : Nat → Nat → Nat) (m N t : Nat) (idx : Nat → Nat) (y : Nat → Bool)
    (n : Nat) (hi : ∀ i j, i < n → j < n → idx i = idx j → i = j) (hN : ∀ i, i < n → idx i < N) : ∀ T,
    sumG g a m N t (xr idx n y) T = sumG g (fun u v => a u (idx v)) m n t y T
  | 0 => rfl
  | T + 1 => by
    show sumG g a m N t (xr idx n y) T + g T (resL a m N t T (xr idx n y) t) =
      sumG g (fun u v => a u (idx v)) m n t y T + g T (resL (fun u v => a u (idx v)) m n t T y t)
    rw [sumG_xr g a m N t idx y n hi hN T, resL_xr a m N t T idx y n hi hN t]

/-- **uniform representations survive restrictions.** -/
theorem rep_restrict (k m N T t : Nat) (F : Nat → (Nat → Bool) → Bool) (idx : Nat → Nat) (n : Nat)
    (hi : ∀ i j, i < n → j < n → idx i = idx j → i = j) (hN : ∀ i, i < n → idx i < N)
    (h : RepU k m N T t F) : RepU k m n T t (fun j y => F j (xr idx n y)) :=
  match h with
  | ⟨g, a, K, hg⟩ => ⟨g, fun j u v => a j u (idx v), fun j y => K j (xr idx n y), fun j y => by
      rw [hg j (xr idx n y), sumG_xr (g j) (a j) m N t idx y n hi hN T]⟩

/-- **the number of ones is preserved.** -/
theorem cnt_xr (idx : Nat → Nat) (y : Nat → Bool) (N n : Nat)
    (hi : ∀ i j, i < n → j < n → idx i = idx j → i = j) (hN : ∀ i, i < n → idx i < N) :
    linF (fun _ => 1) (xr idx n y) N = linF (fun _ => 1) y n :=
  linF_xr (fun _ => 1) idx y N n hi hN

/-- **restricted mixed circuits computing MOD_r need exponentially many terms.** -/
theorem restr_exp (k : Nat) (hk : 1 ≤ k) (hp : LibZp.Prime1 k) (m : Nat) (hm : 1 ≤ m) (B'' j L r l : Nat)
    (hL : (k + 1) ^ j = L) (hr0 : 0 < r) (hr : md r (m * L) ≠ 0) (kind : Nat → Nat) (Sz : Nat → Nat)
    (cc : Nat → Nat → Nat) (ww : Nat → Nat → Nat → Nat) (dd : Nat → Nat) (σ : Nat → Nat → Nat → Nat)
    (N : Nat) (B : Nat → (Nat → Bool) → Bool) (T0 t0 : Nat) (hB0 : RepU k m N T0 t0 B) (idx : Nat → Nat)
    (hi : ∀ i j, i < (m + r * B'') * L → j < (m + r * B'') * L → idx i = idx j → i = j)
    (hN : ∀ i, i < (m + r * B'') * L → idx i < N)
    (hB : m ^ LibAccGTMixH.tmB k kind dd t0 l * (m - 1) < m + r * B'')
    (hf : ∀ y : Nat → Bool, LibAccGTMixH.mixCB k kind Sz cc ww dd σ
      (fun u y' => B u (xr idx ((m + r * B'') * L) y')) l 0 y =
      Nat.beq (md r (linF (fun _ => 1) y ((m + r * B'') * L))) 0) :
    ¬ ((LibAccGTBlock.cB (m + r * B'') m - 1) ^ L * LibAccGTMixH.TmB k kind Sz dd T0 l <
      LibAccGTBlock.cB (m + r * B'') m ^ L) :=
  LibAccGTMixH.mixB_exp k hk hp m hm B'' j L r l hL hr0 hr kind Sz cc ww dd σ _ T0 t0
    (rep_restrict k m N T0 t0 B idx ((m + r * B'') * L) hi hN hB0) hB hf

end LibAccGTRestr

#print axioms LibAccGTRestr.linF_upd_low
#print axioms LibAccGTRestr.linF_upd
#print axioms LibAccGTRestr.xr_off
#print axioms LibAccGTRestr.linF_xr
#print axioms LibAccGTRestr.resL_xr
#print axioms LibAccGTRestr.sumG_xr
#print axioms LibAccGTRestr.rep_restrict
#print axioms LibAccGTRestr.cnt_xr
#print axioms LibAccGTRestr.restr_exp
