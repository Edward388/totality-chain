/-
  lib/acc/AccDegDSym.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 192 (wall W34b): a MOD_6
  gate of any degree d on a monochromatic set. The gate value on the set F of true variables is
  gval a F d = Σ_{1≤t≤d} Σ_{T ⊆ F, |T| = t} a T (coefficients a on monomials). There are ch |F| t monomials of degree t
  in F (len_subs_ch); if all degree-t coefficients agree mod 6 on F, the degree-t part is ch |F| t · β_t mod 6
  (sum_md); and when |F| = 2^α·3^γ with d < 2^α, d < 3^γ, every ch |F| t (1 ≤ t ≤ d) is divisible by 6 (ch6, Kummer),
  so the gate value is ≡ 0 (gval_zero): the gate accepts F.
    sumLL, gval, len_subs_ch, sum_md, ch6, gval_zero
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccRamseyD
import lib.acc.AccMod6Kummer

namespace LibAccDegDSym
open LibMod LibAccSubs LibAccMod6Sym LibAccMod6Kummer

def sumLL (g : List Nat → Nat) : List (List Nat) → Nat
  | [] => 0
  | T :: Ts => g T + sumLL g Ts

/-- Σ_{1≤t≤d} Σ_{T ⊆ F, |T| = t} a T. -/
def gval (a : List Nat → Nat) (F : List Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => gval a F d + sumLL a (subs (d + 1) F)

theorem len_subs_ch : ∀ (t : Nat) (l : List Nat), (subs t l).length = ch l.length t
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | r + 1, a :: l => by
    show ((subs r l).map (List.cons a) ++ subs (r + 1) l).length = ch l.length r + ch l.length (r + 1)
    rw [len_app, len_map_cons, len_subs_ch r l, len_subs_ch (r + 1) l]

theorem sum_md (g : List Nat → Nat) (β : Nat) : ∀ Ts : List (List Nat), (∀ T, T ∈ Ts → md 6 (g T) = β) →
    md 6 (sumLL g Ts) = md 6 (Ts.length * β)
  | [], _ => by
    show md 6 0 = md 6 (0 * β)
    rw [Nat.zero_mul]
  | T :: Ts, h => by
    show md 6 (g T + sumLL g Ts) = md 6 ((Ts.length + 1) * β)
    rw [md_add (by decide) (g T), h T (List.Mem.head _), sum_md g β Ts (fun T' hT' => h T' (List.Mem.tail _ hT')),
      md_add_r (by decide), Nat.succ_mul, Nat.add_comm]

theorem ch6 (α γ t : Nat) (h0 : 0 < t) (h2 : t < 2 ^ α) (h3 : t < 3 ^ γ) : md 6 (ch (2 ^ α * 3 ^ γ) t) = 0 :=
  md_zero_of_dvd (by decide)
    (LibAccAndMod6.six _ (dvd_ch 2 α (3 ^ γ) t (by decide) eu2 h0 h2)
      (by
        rw [Nat.mul_comm]
        exact dvd_ch 3 γ (2 ^ α) t (by decide) eu3 h0 h3))

/-- **A degree-d MOD_6 gate vanishes on a monochromatic set of size 2^α·3^γ.** -/
theorem gval_zero (a : List Nat → Nat) (F : List Nat) (α γ D : Nat) (hF : F.length = 2 ^ α * 3 ^ γ)
    (β : Nat → Nat) (hmono : ∀ t T, t ≤ D → T ∈ subs t F → md 6 (a T) = β t) :
    ∀ d, d ≤ D → d < 2 ^ α → d < 3 ^ γ → md 6 (gval a F d) = 0
  | 0, _, _, _ => rfl
  | d + 1, hD, h2, h3 => by
    show md 6 (gval a F d + sumLL a (subs (d + 1) F)) = 0
    rw [md_add (by decide), gval_zero a F α γ D hF β hmono d (Nat.le_trans (Nat.le_succ d) hD) (Nat.lt_trans (Nat.lt_succ_self d) h2)
      (Nat.lt_trans (Nat.lt_succ_self d) h3), sum_md a (β (d + 1)) _ (hmono (d + 1) · hD), len_subs_ch, hF,
      md_mul (by decide), ch6 α γ (d + 1) (Nat.succ_pos d) h2 h3, Nat.zero_mul]
    rfl

end LibAccDegDSym

#print axioms LibAccDegDSym.len_subs_ch
#print axioms LibAccDegDSym.sum_md
#print axioms LibAccDegDSym.ch6
#print axioms LibAccDegDSym.gval_zero
