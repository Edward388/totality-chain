/-
  lib/acc/AccB3Sig3.lean — T46 shared library, P vs NP cell 5' (round 966, W66quad Q6 part 1). **Bit 2 of the count
  as a Sigma_3-SAT instance.** A 3-bit counter CNF ctr3 n (bits 0, 1, 2 of the count of the first j inputs at tags
  2, 3, 4, and the carry A && x at tag 5, each forced by the 3-input gadget g3 of AccB2Cnf). b3f_succ: bit 2 flips
  exactly when the count is 3 mod 4; C_cnt: the tag-4 sequence is b3f of the count. sig3_b3: Sig3True
  (unitX x n ++ ctr3 n) holds exactly when b3f (cX x n) = true; Y is empty, so the instance is a projection of x.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Sig3
import lib.acc.AccB3Nz
namespace LibAccB3Sig3
set_option autoImplicit false
open LibAccCoEdCnf (Lit litT clT cnfT unitX unit_fix cnf_app)
open LibAccSig3Bin (Sig3True comb)
open LibAccB2Cnf (cX g3 g3_eq cnf_app_eq fa fb A B AB_cnt xor_self_n xor_eq lit_t lit_f par)
open LibAccB2Forms (bit1)
open LibAccB3Nz (b3f)

theorem b3f_succ : ∀ c, b3f (c + 1) = xor (b3f c) (bit1 c && par c)
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | c + 8 => by
    show b3f (c + 1) = xor (b3f c) (bit1 (c + 4 + 4) && par (c + 2 + 2 + 2 + 2))
    rw [b3f_succ c]; rfl

def fd (u _v w : Bool) : Bool := u && w
def fc (u v w : Bool) : Bool := xor u (v && w)

def C (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | j + 1 => xor (C x j) (B x j && (A x j && x j))

theorem C_cnt (x : Nat → Bool) : ∀ j, C x j = b3f (cX x j)
  | 0 => rfl
  | j + 1 => by
    show xor (C x j) (B x j && (A x j && x j)) = b3f (cX x j + cond (x j) 1 0)
    rw [C_cnt x j, (AB_cnt x j).1, (AB_cnt x j).2]
    cases x j with
    | false => show xor (b3f (cX x j)) (bit1 (cX x j) && (par (cX x j) && false)) = b3f (cX x j)
               rw [Bool.and_false, Bool.and_false, Bool.xor_false]
    | true => show xor (b3f (cX x j)) (bit1 (cX x j) && (par (cX x j) && true)) = b3f (cX x j + 1)
              rw [Bool.and_true, b3f_succ]

/-- one step of the 3-bit counter: bits 0, 1, 2 at tags 2, 3, 4; tag 5 holds A && x. -/
def stp3 (j : Nat) : List (List Lit) :=
  g3 fa (2, j) (3, j) (0, j) (2, j + 1) ++ (g3 fb (2, j) (3, j) (0, j) (3, j + 1) ++
    (g3 fd (2, j) (2, j) (0, j) (5, j) ++ g3 fc (4, j) (3, j) (5, j) (4, j + 1)))

def steps3 : Nat → List (List Lit)
  | 0 => []
  | j + 1 => steps3 j ++ stp3 j

def ctr3 (n : Nat) : List (List Lit) :=
  [(false, (2, 0))] :: [(false, (3, 0))] :: [(false, (4, 0))] :: (steps3 n ++ [[(true, (4, n))]])

theorem steps3_sound (α : Nat × Nat → Bool) (x : Nat → Bool) (h0 : α (2, 0) = false) (h1 : α (3, 0) = false)
    (h2 : α (4, 0) = false) :
    ∀ n, (∀ p, p < n → α (0, p) = x p) → cnfT α (steps3 n) = true →
      α (2, n) = A x n ∧ α (3, n) = B x n ∧ α (4, n) = C x n
  | 0, _, _ => ⟨h0, h1, h2⟩
  | j + 1, hx, h => by
    have hs : cnfT α (steps3 j ++ stp3 j) = true := h
    obtain ⟨hj, hg⟩ := cnf_app α _ _ hs
    obtain ⟨ha, hg2⟩ := cnf_app α _ _ hg
    obtain ⟨hb, hg3⟩ := cnf_app α _ _ hg2
    obtain ⟨hd, hc⟩ := cnf_app α _ _ hg3
    obtain ⟨ia, ib, ic⟩ := steps3_sound α x h0 h1 h2 j (fun p hp => hx p (Nat.lt_succ_of_lt hp)) hj
    rw [g3_eq] at ha hb hd hc
    have ex := hx j (Nat.lt_succ_self j)
    have dd : α (5, j) = (A x j && x j) := by
      refine (xor_eq hd).trans ?_
      show (α (2, j) && α (0, j)) = (A x j && x j); rw [ia, ex]
    refine ⟨(xor_eq ha).trans ?_, (xor_eq hb).trans ?_, (xor_eq hc).trans ?_⟩
    · show xor (α (2, j)) (α (0, j)) = xor (A x j) (x j); rw [ia, ex]
    · show xor (α (3, j)) (α (2, j) && α (0, j)) = xor (B x j) (A x j && x j); rw [ia, ib, ex]
    · show xor (α (4, j)) (α (3, j) && α (5, j)) = xor (C x j) (B x j && (A x j && x j)); rw [ic, ib, dd]

/-- **Soundness: unitX x n ++ ctr3 n satisfied gives bit 2 of the count.** -/
theorem ctr3_sound (α : Nat × Nat → Bool) (x : Nat → Bool) (n : Nat) (h : cnfT α (unitX x n ++ ctr3 n) = true) :
    b3f (cX x n) = true := by
  obtain ⟨hu, hc⟩ := cnf_app α _ _ h
  have hx := unit_fix α x n hu
  have hc' : (clT α [(false, (2, 0))] && (clT α [(false, (3, 0))] && (clT α [(false, (4, 0))] &&
      cnfT α (steps3 n ++ [[(true, (4, n))]])))) = true := hc
  cases e1 : clT α [(false, (2, 0))] with
  | false => rw [e1] at hc'; exact Bool.noConfusion hc'
  | true =>
    cases e2 : clT α [(false, (3, 0))] with
    | false => rw [e1, e2] at hc'; exact Bool.noConfusion hc'
    | true =>
      cases e3 : clT α [(false, (4, 0))] with
      | false => rw [e1, e2, e3] at hc'; exact Bool.noConfusion hc'
      | true =>
        rw [e1, e2, e3] at hc'
        obtain ⟨hs, hl⟩ := cnf_app α _ _ hc'
        have hl' : (clT α [(true, (4, n))] && true) = true := hl
        have hb : α (4, n) = true := lit_t (by cases e : clT α [(true, (4, n))] with
          | true => rfl
          | false => rw [e] at hl'; exact Bool.noConfusion hl')
        obtain ⟨_, _, ic⟩ := steps3_sound α x (lit_f e1) (lit_f e2) (lit_f e3) n hx hs
        rw [← C_cnt x n, ← ic]; exact hb

theorem steps3_any (α : Nat × Nat → Bool) (x : Nat → Bool) (h0 : ∀ j, α (0, j) = x j)
    (h2 : ∀ j, α (2, j) = A x j) (h3 : ∀ j, α (3, j) = B x j) (h4 : ∀ j, α (4, j) = C x j)
    (h5 : ∀ j, α (5, j) = (A x j && x j)) : ∀ n, cnfT α (steps3 n) = true
  | 0 => rfl
  | j + 1 => by
    show cnfT α (steps3 j ++ stp3 j) = true
    unfold stp3
    rw [cnf_app_eq, cnf_app_eq, cnf_app_eq, cnf_app_eq, g3_eq, g3_eq, g3_eq, g3_eq,
      steps3_any α x h0 h2 h3 h4 h5 j, h0, h2, h2, h3, h3, h4, h4, h5]
    show (true && ((!(xor (xor (A x j) (x j)) (xor (A x j) (x j)))) && ((!(xor (xor (B x j) (A x j && x j)) (xor (B x j) (A x j && x j))))
      && ((!(xor (A x j && x j) (A x j && x j))) && (!(xor (xor (C x j) (B x j && (A x j && x j))) (xor (C x j) (B x j && (A x j && x j))))))))) = true
    rw [xor_self_n, xor_self_n, xor_self_n, xor_self_n]; rfl

theorem ctr3_complete_any (α : Nat × Nat → Bool) (x : Nat → Bool) (n : Nat) (h0 : ∀ j, α (0, j) = x j)
    (h2 : ∀ j, α (2, j) = A x j) (h3 : ∀ j, α (3, j) = B x j) (h4 : ∀ j, α (4, j) = C x j)
    (h5 : ∀ j, α (5, j) = (A x j && x j)) (h : b3f (cX x n) = true) :
    cnfT α (unitX x n ++ ctr3 n) = true := by
  rw [cnf_app_eq, LibAccB2Sig3.unit_any α x h0 n]
  show (true && (((!α (2, 0)) || false) && (((!α (3, 0)) || false) && (((!α (4, 0)) || false) &&
    cnfT α (steps3 n ++ [[(true, (4, n))]]))))) = true
  rw [cnf_app_eq, steps3_any α x h0 h2 h3 h4 h5 n, h2, h3, h4]
  show (true && ((true || false) && ((true || false) && ((true || false) && (true && ((α (4, n) || false) && true)))))) = true
  rw [h4, C_cnt x n, h]; rfl

def cZ3 (x : Nat → Bool) (v : Nat × Nat) : Bool :=
  match v.1 with
  | 0 => A x v.2
  | 1 => B x v.2
  | 2 => C x v.2
  | 3 => (A x v.2 && x v.2)
  | _ => false

/-- **Bit 2 of the count is a Sigma_3-SAT instance with X fixed by unit clauses.** -/
theorem sig3_b3 (x : Nat → Bool) (n : Nat) : Sig3True (unitX x n ++ ctr3 n) ↔ b3f (cX x n) = true :=
  ⟨fun ⟨a, h⟩ => by
    obtain ⟨c, hc⟩ := h (fun _ => false)
    exact ctr3_sound _ x n hc,
   fun hb => ⟨x, fun b => ⟨cZ3 x, ctr3_complete_any (comb x b (cZ3 x)) x n (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
     (fun _ => rfl) (fun _ => rfl) hb⟩⟩⟩

end LibAccB3Sig3

#print axioms LibAccB3Sig3.b3f_succ
#print axioms LibAccB3Sig3.fd
#print axioms LibAccB3Sig3.fc
#print axioms LibAccB3Sig3.C
#print axioms LibAccB3Sig3.C_cnt
#print axioms LibAccB3Sig3.stp3
#print axioms LibAccB3Sig3.steps3
#print axioms LibAccB3Sig3.ctr3
#print axioms LibAccB3Sig3.steps3_sound
#print axioms LibAccB3Sig3.ctr3_sound
#print axioms LibAccB3Sig3.steps3_any
#print axioms LibAccB3Sig3.ctr3_complete_any
#print axioms LibAccB3Sig3.cZ3
#print axioms LibAccB3Sig3.sig3_b3
