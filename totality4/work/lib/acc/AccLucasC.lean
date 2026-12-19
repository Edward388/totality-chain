/-
  lib/acc/AccLucasC.lean — T46 shared library, ACC0 groundwork (P vs NP step 3, Beigel–Tarui): a MOD p^e gate on
  a count c is the OR, over j < e, of MOD p gates on the binomial coefficients C(c, p^j) (lib/acc/AccLucasB).
    lucas_pp         C(q + c, i) ≡ C(c, i) + C(c, i − q) (mod p), q = p^j
    C_digit          C(q·t + r, q) ≡ t (mod p) for r < q
    C_pp_digit       C(c, p^j) ≡ ⌊c / p^j⌋ (mod p)
    md_split         c mod (a·b) = a · ((c / a) mod b) + c mod a
    modB_split       MOD a·b (c) = MOD a (c) OR MOD b (c / a)
    anyC p e c       OR over j < e of MOD p (C(c, p^j))
    modB_pp_any      MOD p^e (c) = anyC p e c
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLucasB
import lib.acc.AccCRT

namespace LibAccLucasC
open LibMod LibBinom LibVandermonde LibZp LibAccLucasA LibAccLucasB LibAccFermatInd LibAccCRT

variable {k : Nat} (hp : Prime1 k)

include hp in
theorem lucas_pp (j c i : Nat) :
    md (k + 1) (C (pp (k + 1) j + c) i) = md (k + 1) (C c i + shiftBy (pp (k + 1) j) (C c) i) := by
  have hn : 0 < k + 1 := Nat.succ_pos k
  rw [← vandermonde c (pp (k + 1) j) i, conv_md hn (C c) i _ _ (C_pp_md hp j), conv_add, conv_d0, conv_shiftBy,
    shiftBy_ext (conv d0 (C c)) (C c) (conv_d0 (C c))]

theorem C_lt_zero {r q : Nat} (h : r < q) : C r q = 0 := by
  match Nat.le.dest h with
  | ⟨t, e⟩ => rw [← e]; exact C_gt r t

include hp in
/-- **C(q·t + r, q) ≡ t (mod p)**, q = p^j, r < q. -/
theorem C_digit (j r : Nat) (hr : r < pp (k + 1) j) : ∀ t,
    md (k + 1) (C (pp (k + 1) j * t + r) (pp (k + 1) j)) = md (k + 1) t
  | 0 => by rw [Nat.mul_zero, Nat.zero_add, C_lt_zero hr]
  | t + 1 => by
    have hn : 0 < k + 1 := Nat.succ_pos k
    rw [show pp (k + 1) j * (t + 1) + r = pp (k + 1) j + (pp (k + 1) j * t + r) by lib_nat, lucas_pp hp,
      show shiftBy (pp (k + 1) j) (C (pp (k + 1) j * t + r)) (pp (k + 1) j) = C (pp (k + 1) j * t + r) 0 from
        shiftBy_add _ _ 0, C_zero_right, md_add hn, C_digit j r hr t,
      ← md_add hn]

include hp in
/-- **C(c, p^j) ≡ ⌊c / p^j⌋ (mod p).** -/
theorem C_pp_digit (j c : Nat) : md (k + 1) (C c (pp (k + 1) j)) = md (k + 1) (dv (pp (k + 1) j) c) := by
  have hq := pp_pos (Nat.succ_pos k) j
  have hs := spec (pp (k + 1) j) c
  have h := C_digit hp j (md (pp (k + 1) j) c) (md_lt hq c) (dv (pp (k + 1) j) c)
  rw [← hs] at h; exact h

/-- c mod (a·b) and c / (a·b) through c / a. -/
theorem md_split {a b : Nat} (ha : 0 < a) (hb : 0 < b) (c : Nat) :
    md (a * b) c = a * md b (dv a c) + md a c ∧ dv (a * b) c = dv b (dv a c) := by
  have h1 := spec a c
  have h2 := spec b (dv a c)
  have l1 := md_lt hb (dv a c)
  have l2 := md_lt ha c
  have hr : a * md b (dv a c) + md a c < a * b :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left l2 (a * md b (dv a c))) (Nat.mul_le_mul_left a l1)
  have e : c = a * b * dv b (dv a c) + (a * md b (dv a c) + md a c) := by
    generalize hd1 : dv a c = d1 at h1 h2 ⊢
    generalize dv b d1 = d2 at h2 ⊢; generalize md b d1 = r2 at h2 ⊢; generalize md a c = r1 at h1 ⊢
    rw [h1, h2]; lib_nat
  exact md_unique hr e

/-- **MOD a·b (c) = MOD a (c) OR MOD b (c / a).** -/
theorem modB_split {a b : Nat} (ha : 0 < a) (hb : 0 < b) (c : Nat) :
    modB (a * b) c = (modB a c || modB b (dv a c)) := by
  unfold modB; rw [(md_split ha hb c).1]
  match a, ha with
  | a' + 1, _ =>
    match md (a' + 1) c, md b (dv (a' + 1) c) with
    | 0, 0 => rfl
    | 0, _ + 1 => rfl
    | _ + 1, _ => rfl

/-- OR over j < e of MOD p (C(c, p^j)). -/
def anyC (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | e + 1, c => anyC p e c || modB p (C c (pp p e))

theorem pp_succ' (p e : Nat) : pp p (e + 1) = pp p e * p := Nat.mul_comm p (pp p e)

include hp in
/-- **MOD p^e = OR over j < e of MOD p on C(c, p^j)** (Beigel–Tarui / Lucas). -/
theorem modB_pp_any : ∀ e c, modB (pp (k + 1) e) c = anyC (k + 1) e c
  | 0, c => by show modB 1 c = false; unfold modB; rw [(md_unique (Nat.succ_pos 0) (show c = 1 * c + 0 by lib_nat)).1]
  | e + 1, c => by
    have hn : 0 < k + 1 := Nat.succ_pos k
    rw [pp_succ', modB_split (pp_pos hn e) hn, modB_pp_any e c]
    show _ = (anyC (k + 1) e c || modB (k + 1) (C c (pp (k + 1) e)))
    have h : modB (k + 1) (C c (pp (k + 1) e)) = modB (k + 1) (dv (pp (k + 1) e) c) := by
      unfold modB; rw [C_pp_digit hp]
    rw [h]

end LibAccLucasC

#print axioms LibAccLucasC.lucas_pp
#print axioms LibAccLucasC.C_lt_zero
#print axioms LibAccLucasC.C_digit
#print axioms LibAccLucasC.C_pp_digit
#print axioms LibAccLucasC.md_split
#print axioms LibAccLucasC.modB_split
#print axioms LibAccLucasC.anyC
#print axioms LibAccLucasC.pp_succ'
#print axioms LibAccLucasC.modB_pp_any
