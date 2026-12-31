/-
  lib/acc/AccResidP.lean — T46 shared library, P vs NP cell 5' (round 257, route (ii) for a general prime p: Smolensky
  counting modulo p, first piece): the residue of an integer modulo P = k + 1 as a natural number below P, without
  Int.emod (rp: md P n on Int.ofNat n and md P (k(n+1)) on Int.negSucc n); a ≡ rp a (mod P) (rp_dv), congruent integers
  have the same residue (rp_eq), small naturals are their own residue (rp_nat). And interpolation modulo an odd
  p = 2h − 1 in the ±1 basis: every function on {0,1}^k is a ±1-multilinear polynomial modulo p (interpP_ev), using
  2h ≡ 1 (mod p) in place of 2·2 ≡ 1 (mod 3) (the p-analogues of AccResid3 and AccYBasis.interp_ev).
    rp, rp_lt, castLp, rp_dv, rp_eq, rp_nat, interpP, interpP_ev
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccFpDeg
import lib.Chi11

namespace LibAccResidP
open LibMod LibAccYBasis LibAccFpDeg

def rp (k : Nat) : Int → Nat
  | Int.ofNat n => md (k + 1) n
  | Int.negSucc n => md (k + 1) (k * (n + 1))

theorem rp_lt (k : Nat) : ∀ a : Int, rp k a < k + 1
  | Int.ofNat n => md_lt (Nat.succ_pos k) n
  | Int.negSucc n => md_lt (Nat.succ_pos k) (k * (n + 1))

theorem castLp (k q r : Nat) : ((((k + 1) * q + r : Nat)) : Int) = ((k + 1 : Nat) : Int) * (q : Int) + (r : Int) := by
  rw [Int.natCast_add, Int.natCast_mul]

theorem rp_dv (k : Nat) : ∀ a : Int, CongM ((k + 1 : Nat) : Int) a (rp k a)
  | Int.ofNat n => by
    have s := spec (k + 1) n
    show CongM _ (n : Int) ((md (k + 1) n : Nat) : Int)
    generalize dv (k + 1) n = q at s
    generalize md (k + 1) n = r at s
    have e : (n : Int) = ((k + 1 : Nat) : Int) * (q : Int) + (r : Int) := by rw [← castLp k q r, ← s]
    refine ⟨q, ?_⟩
    rw [e]; generalize ((k + 1 : Nat) : Int) = P; generalize (q : Int) = Q; generalize (r : Int) = R; lib_int
  | Int.negSucc n => by
    have s := spec (k + 1) (k * (n + 1))
    show CongM _ (Int.negSucc n) ((md (k + 1) (k * (n + 1)) : Nat) : Int)
    generalize dv (k + 1) (k * (n + 1)) = q at s
    generalize md (k + 1) (k * (n + 1)) = r at s
    have e : (k : Int) * ((n : Int) + 1) = ((k + 1 : Nat) : Int) * (q : Int) + (r : Int) := by
      rw [← castLp k q r, ← s, Int.natCast_mul, Int.natCast_add]; rfl
    have en : Int.negSucc n = -((n : Int) + 1) := rfl
    have ek : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by rw [Int.natCast_add]; rfl
    refine ⟨(q : Int) - ((n : Int) + 1), ?_⟩
    rw [en]
    have er : (r : Int) = (k : Int) * ((n : Int) + 1) - ((k + 1 : Nat) : Int) * (q : Int) := by
      rw [e]; generalize ((k + 1 : Nat) : Int) = P; generalize (q : Int) = Q; generalize (r : Int) = R; lib_int
    rw [er, ek]; generalize (q : Int) = Q; generalize (n : Int) = N; generalize (k : Int) = K; lib_int

/-- **Congruent integers have the same residue.** -/
theorem rp_eq (k : Nat) {a b : Int} (h : CongM ((k + 1 : Nat) : Int) a b) : rp k a = rp k b := by
  have hc : CongM ((k + 1 : Nat) : Int) ((rp k a : Nat) : Int) ((rp k b : Nat) : Int) :=
    cm_trans (cm_symm (rp_dv k a)) (cm_trans h (rp_dv k b))
  obtain ⟨t, ht⟩ := hc
  have hm := LibChi11.md_eq_of_idv (n := k + 1) (Nat.succ_pos k) ⟨t, ht⟩
  rw [md_of_lt (Nat.succ_pos k) (rp_lt k a), md_of_lt (Nat.succ_pos k) (rp_lt k b)] at hm
  exact hm

theorem rp_nat (k : Nat) {v : Nat} (h : v < k + 1) : rp k (v : Int) = v := md_of_lt (Nat.succ_pos k) h

/-- interpolation modulo p = 2h − 1 in the ±1 basis. -/
def interpP (h : Int) : (k : Nat) → (List Bool → Int) → YP k
  | 0, g => g []
  | k + 1, g =>
    (smul h k (addP k (interpP h k (fun x => g (false :: x))) (interpP h k (fun x => g (true :: x)))),
     smul h k (subP k (interpP h k (fun x => g (false :: x))) (interpP h k (fun x => g (true :: x)))))

/-- **Every function on the cube is a ±1-multilinear polynomial modulo p = 2h − 1.** -/
theorem interpP_ev (h : Int) : ∀ (k : Nat) (g : List Bool → Int) (x : List Bool), x.length = k →
    CongM (2 * h - 1) (evL k (interpP h k g) x) (g x)
  | 0, g, [], _ => cm_refl _ _
  | 0, _, _ :: _, hx => Nat.noConfusion hx
  | _ + 1, _, [], hx => Nat.noConfusion hx
  | k + 1, g, b :: x, hx => by
    have hx' : x.length = k := Nat.succ.inj hx
    obtain ⟨t0, h0⟩ := interpP_ev h k (fun x => g (false :: x)) x hx'
    obtain ⟨t1, h1⟩ := interpP_ev h k (fun x => g (true :: x)) x hx'
    show CongM _ (evL k (smul h k (addP k (interpP h k (fun x => g (false :: x))) (interpP h k (fun x => g (true :: x))))) x +
      yv b * evL k (smul h k (subP k (interpP h k (fun x => g (false :: x))) (interpP h k (fun x => g (true :: x))))) x) (g (b :: x))
    rw [ev_smul, ev_smul, ev_add, ev_sub]
    generalize evL k (interpP h k (fun x => g (false :: x))) x = A0 at h0 ⊢
    generalize evL k (interpP h k (fun x => g (true :: x))) x = A1 at h1 ⊢
    have e0 : g (false :: x) = A0 - (2 * h - 1) * t0 := by rw [← h0]; generalize g (false :: x) = u; lib_int
    have e1 : g (true :: x) = A1 - (2 * h - 1) * t1 := by rw [← h1]; generalize g (true :: x) = u; lib_int
    cases b with
    | false =>
      refine ⟨A0 + t0, ?_⟩
      show h * (A0 + A1) + 1 * (h * (A0 - A1)) - g (false :: x) = (2 * h - 1) * (A0 + t0)
      rw [e0]; lib_int
    | true =>
      refine ⟨A1 + t1, ?_⟩
      show h * (A0 + A1) + -1 * (h * (A0 - A1)) - g (true :: x) = (2 * h - 1) * (A1 + t1)
      rw [e1]; lib_int

end LibAccResidP

#print axioms LibAccResidP.rp_lt
#print axioms LibAccResidP.castLp
#print axioms LibAccResidP.rp_dv
#print axioms LibAccResidP.rp_eq
#print axioms LibAccResidP.rp_nat
#print axioms LibAccResidP.interpP_ev
