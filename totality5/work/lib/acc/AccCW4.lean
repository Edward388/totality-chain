import lib.acc.AccCW3
/-
  lib/acc/AccCW4.lean — T46 shared library, P vs NP cell 5' (round 319, wall W50a). Chevalley–Warning over F_3 for
  general systems: f_i (i < r) are lists of square monomials (AccCW1 terms) with all terms of length ≤ d_i. If
  2 · Σ_{i<r} d_i < N, there is a nonzero x ∈ {0,1,2}^N with f_i(x) ≡ 0 (mod 3) for all i < r (cw_gen). Proof as in
  AccCW3: Π_{i<r} (1 + 2 f_i^2) is a term list of length ≤ 2 Σ d_i (lenLe_polyG), its cube sum vanishes mod 3, Fermat
  turns it into the indicator of common zeros, and the search srchNZ finds a nonzero one.
    gL, evL_g, lenLe_g, sumD, polyG, polyGV, evL_polyG, lenLe_polyG, cwg_sum, allG, polyG_md, prodL_ext, evL_ext,
    allG_ext, posL, prodL_zero, evL_zeroL, allG_zero, allG_spec, indG, cw_gen
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccCW4
open LibMod
open LibAccCW1 (sumAll prodL evT evL lenOK terms_vanish sumAll_congr)
open LibAccCW2 (mulL scaleL evL_mul evL_scale lenLe lenLe_mul lenLe_scale lenLe_ok)
open LibAccCW3 (ferm sumAll_md srchNZ nz_some nz_none Box)

/-- 1 + 2 f^2 as a term list. -/
def gL (f : List (Prod Nat (List Nat))) : List (Prod Nat (List Nat)) := (1, []) :: scaleL (2, []) (mulL f f)

theorem evL_g (f : List (Prod Nat (List Nat))) (x : Nat → Nat) : evL (gL f) x = 1 + 2 * (evL f x * evL f x) := by
  show 1 * 1 + evL (scaleL (2, []) (mulL f f)) x = _
  rw [evL_scale, evL_mul]
  show 1 * 1 + 2 * 1 * (evL f x * evL f x) = _
  rw [Nat.mul_one, Nat.mul_one]

theorem lenLe_g (f : List (Prod Nat (List Nat))) (d : Nat) (h : lenLe d f) : lenLe (d + d) (gL f) :=
  ⟨Nat.zero_le _, by
    have q := lenLe_scale 0 (d + d) (2, []) (Nat.le_refl 0) _ (lenLe_mul d d _ _ h h)
    rw [Nat.zero_add] at q; exact q⟩

def sumD (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => sumD d r + (d r + d r)

def polyG (f : Nat → List (Prod Nat (List Nat))) : Nat → List (Prod Nat (List Nat))
  | 0 => [(1, [])]
  | r + 1 => mulL (polyG f r) (gL (f r))

def polyGV (f : Nat → List (Prod Nat (List Nat))) (x : Nat → Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => polyGV f x r * (1 + 2 * (evL (f r) x * evL (f r) x))

theorem evL_polyG (f : Nat → List (Prod Nat (List Nat))) (x : Nat → Nat) : ∀ r, evL (polyG f r) x = polyGV f x r
  | 0 => rfl
  | r + 1 => by
    show evL (mulL (polyG f r) (gL (f r))) x = _
    rw [evL_mul, evL_polyG f x r, evL_g]; rfl

theorem lenLe_polyG (f : Nat → List (Prod Nat (List Nat))) (d : Nat → Nat) (hd : ∀ i, lenLe (d i) (f i)) :
    ∀ r, lenLe (sumD d r) (polyG f r)
  | 0 => ⟨Nat.le_refl 0, trivial⟩
  | r + 1 => lenLe_mul _ _ _ _ (lenLe_polyG f d hd r) (lenLe_g (f r) (d r) (hd r))

theorem cwg_sum (f : Nat → List (Prod Nat (List Nat))) (d : Nat → Nat) (hd : ∀ i, lenLe (d i) (f i)) (N r : Nat)
    (h : sumD d r < N) : md 3 (sumAll N (fun x => polyGV f x r)) = 0 := by
  rw [sumAll_congr N (fun x => polyGV f x r) (evL (polyG f r)) (fun x => (evL_polyG f x r).symm)]
  exact terms_vanish N _ (lenLe_ok _ N h _ (lenLe_polyG f d hd r))

def allG (f : Nat → List (Prod Nat (List Nat))) (x : Nat → Nat) : Nat → Bool
  | 0 => true
  | r + 1 => allG f x r && Nat.beq (md 3 (evL (f r) x)) 0

theorem polyG_md (f : Nat → List (Prod Nat (List Nat))) (x : Nat → Nat) : ∀ r, md 3 (polyGV f x r) = cond (allG f x r) 1 0
  | 0 => rfl
  | r + 1 => by
    show md 3 (polyGV f x r * (1 + 2 * (evL (f r) x * evL (f r) x))) = cond (allG f x r && Nat.beq (md 3 (evL (f r) x)) 0) 1 0
    rw [md_mul (by decide : 0 < 3), polyG_md f x r, ferm]
    cases allG f x r <;> cases Nat.beq (md 3 (evL (f r) x)) 0 <;> rfl

theorem prodL_ext (x y : Nat → Nat) (h : ∀ i, x i = y i) : ∀ J, prodL x J = prodL y J
  | [] => rfl
  | j :: J => by
    show x j * x j * prodL x J = y j * y j * prodL y J
    rw [h j, prodL_ext x y h J]

theorem evL_ext (x y : Nat → Nat) (h : ∀ i, x i = y i) : ∀ ts, evL ts x = evL ts y
  | [] => rfl
  | t :: ts => by
    show t.1 * prodL x t.2 + evL ts x = t.1 * prodL y t.2 + evL ts y
    rw [prodL_ext x y h, evL_ext x y h ts]

theorem allG_ext (f : Nat → List (Prod Nat (List Nat))) (x y : Nat → Nat) (h : ∀ i, x i = y i) :
    ∀ r, allG f x r = allG f y r
  | 0 => rfl
  | r + 1 => by
    show (allG f x r && Nat.beq (md 3 (evL (f r) x)) 0) = (allG f y r && Nat.beq (md 3 (evL (f r) y)) 0)
    rw [allG_ext f x y h r, evL_ext x y h]

/-- a list with only terms of positive length vanishes at 0, so constant terms must be absent. -/
def posL : List (Prod Nat (List Nat)) → Prop
  | [] => True
  | t :: ts => 0 < t.2.length ∧ posL ts

theorem prodL_zero : ∀ J : List Nat, 0 < J.length → prodL (fun _ => 0) J = 0
  | [], h => absurd h (Nat.lt_irrefl 0)
  | _ :: J, _ => by show 0 * 0 * prodL (fun _ => 0) J = 0; rw [Nat.zero_mul]

theorem evL_zeroL : ∀ ts, posL ts → evL ts (fun _ => 0) = 0
  | [], _ => rfl
  | t :: ts, ⟨h1, h2⟩ => by
    show t.1 * prodL (fun _ => 0) t.2 + evL ts (fun _ => 0) = 0
    rw [prodL_zero t.2 h1, Nat.mul_zero, evL_zeroL ts h2]

theorem allG_zero (f : Nat → List (Prod Nat (List Nat))) (hp : ∀ i, posL (f i)) : ∀ r, allG f (fun _ => 0) r = true
  | 0 => rfl
  | r + 1 => by
    show (allG f (fun _ => 0) r && Nat.beq (md 3 (evL (f r) (fun _ => 0))) 0) = true
    rw [allG_zero f hp r, evL_zeroL (f r) (hp r)]; rfl

theorem allG_spec (f : Nat → List (Prod Nat (List Nat))) (x : Nat → Nat) : ∀ r, allG f x r = true →
    ∀ i, i < r → md 3 (evL (f i) x) = 0
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | r + 1, h, i, hi => by
    have q : (allG f x r && Nat.beq (md 3 (evL (f r) x)) 0) = true := h
    cases ha : allG f x r
    · rw [ha] at q; exact Bool.noConfusion q
    · rw [ha] at q
      match Nat.lt_or_ge i r with
      | .inl hl => exact allG_spec f x r ha i hl
      | .inr hg =>
        have e : i = r := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
        rw [e]; exact Nat.eq_of_beq_eq_true q

def indG (f : Nat → List (Prod Nat (List Nat))) (r : Nat) (x : Nat → Nat) : Nat := cond (allG f x r) 1 0

/-- **General Chevalley–Warning over F_3: if 2 Σ d_i < N, the system f_i ≡ 0 (i < r) has a nonzero solution in
  {0,1,2}^N.** -/
theorem cw_gen (f : Nat → List (Prod Nat (List Nat))) (d : Nat → Nat) (hd : ∀ i, lenLe (d i) (f i))
    (hp : ∀ i, posL (f i)) (N r : Nat) (h : sumD d r < N) :
    ∃ x, Box x ∧ (∃ j, j < N ∧ x j ≠ 0) ∧ ∀ i, i < r → md 3 (evL (f i) x) = 0 := by
  cases hs : srchNZ N (indG f r) with
  | some x =>
    match nz_some N _ x hs with
    | ⟨r1, r2, r3⟩ =>
      refine ⟨x, r2, r3, allG_spec f x r ?_⟩
      cases ha : allG f x r
      · exact absurd (show indG f r x = 0 by show cond (allG f x r) 1 0 = 0; rw [ha]; rfl) r1
      · rfl
  | none =>
    have e := nz_none N (indG f r) (fun x y e => by show cond _ 1 0 = cond _ 1 0; rw [allG_ext f x y e r]) hs
    have c := cwg_sum f d hd N r h
    rw [sumAll_md, sumAll_congr N (fun x => md 3 (polyGV f x r)) (indG f r) (fun x => polyG_md f x r), e] at c
    have z : indG f r (fun _ => 0) = 1 := by show cond (allG f (fun _ => 0) r) 1 0 = 1; rw [allG_zero f hp]; rfl
    rw [z] at c
    exact absurd c (by decide)

end LibAccCW4

#print axioms LibAccCW4.evL_g
#print axioms LibAccCW4.lenLe_g
#print axioms LibAccCW4.evL_polyG
#print axioms LibAccCW4.lenLe_polyG
#print axioms LibAccCW4.cwg_sum
#print axioms LibAccCW4.polyG_md
#print axioms LibAccCW4.prodL_ext
#print axioms LibAccCW4.evL_ext
#print axioms LibAccCW4.allG_ext
#print axioms LibAccCW4.prodL_zero
#print axioms LibAccCW4.evL_zeroL
#print axioms LibAccCW4.allG_zero
#print axioms LibAccCW4.allG_spec
#print axioms LibAccCW4.cw_gen
