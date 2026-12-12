/-
  lang/KoszulAll — T52 (tool for T21), cycle 804: **the Koszul complex of a regular sequence is exact in every positive degree,
  every length n**.
  The Koszul complex K(x₀, …, x_(n−1)) is built recursively as a mapping cone: K(x₀…x_n) = cone(x_n : K(x₀…x_(n−1)) → K(x₀…x_(n−1))),
    KC 0 n = R,   KC (k+1) 0 = 0,   KC (k+1) (n+1) = KC (k+1) n × KC k n,
    d (u, v) = (d u + (−1)^(k+1) x_n v, d v)      (degree 0 of the new factor: d (u, v) = d u + x_n v).
    KZ, KA, KS        zero, addition, scalar multiplication (componentwise, by recursion)
    ks_add, ka4, ks_comm, cancel     the module laws used
    d_add, d_smul     d is linear
    surj, img         d : KC 1 n → R has image exactly the ideal (x₀, …, x_(n−1))
    exact             Reg x n (KoszulN) ⇒ every cycle of degree k + 1 ≥ 1 is a boundary: H_(k+1)(x; R) = 0 for all k, n
  Proof of exact: induction on n; for z = (u, v) with d z = 0, v is a cycle (or, in degree 1, x_n v ∈ (x₀…x_(n−1)) so v is in the
  ideal by regularity), so v = d w'; then u − (±x_n) w' is a cycle of K(x₀…x_(n−1)), = d t, and z = d (t, w').
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.KoszulN

namespace KoszulAll

open DetChain FiniteRecChain KoszulN

/-- degree k + 1 over n generators: KCn prev 0 = 0, KCn prev (n+1) = KCn prev n × prev n. -/
@[reducible] def KCn (prev : Nat → Type) : Nat → Type
  | 0 => Unit
  | n + 1 => KCn prev n × prev n

@[reducible] def KC (R : Type) : Nat → Nat → Type
  | 0 => fun _ => R
  | k + 1 => KCn (KC R k)

variable {R : Type} (K : CRing R) (x : Nat → R)

noncomputable def KZ : (k : Nat) → (n : Nat) → KC R k n
  | 0 => fun _ => K.zero
  | k + 1 => fun n => Nat.rec (motive := fun n => KC R (k + 1) n) () (fun n acc => (acc, KZ k n)) n

noncomputable def KA : (k : Nat) → (n : Nat) → KC R k n → KC R k n → KC R k n
  | 0 => fun _ a b => K.add a b
  | k + 1 => fun n => Nat.rec (motive := fun n => KC R (k + 1) n → KC R (k + 1) n → KC R (k + 1) n)
      (fun _ _ => ()) (fun n acc a b => (acc a.1 b.1, KA k n a.2 b.2)) n

noncomputable def KS (c : R) : (k : Nat) → (n : Nat) → KC R k n → KC R k n
  | 0 => fun _ a => K.mul c a
  | k + 1 => fun n => Nat.rec (motive := fun n => KC R (k + 1) n → KC R (k + 1) n)
      (fun _ => ()) (fun n acc a => (acc a.1, KS c k n a.2)) n

def sg : Nat → R
  | 0 => K.one
  | k + 1 => K.neg (sg k)

noncomputable def d : (k : Nat) → (n : Nat) → KC R (k + 1) n → KC R k n
  | 0 => fun n => Nat.rec (motive := fun n => KC R 1 n → KC R 0 n)
      (fun _ => K.zero) (fun n acc z => K.add (acc z.1) (K.mul (x n) z.2)) n
  | k + 1 => fun n => Nat.rec (motive := fun n => KC R (k + 2) n → KC R (k + 1) n)
      (fun _ => ()) (fun n acc z => (KA K (k + 1) n (acc z.1) (KS K (K.mul (sg K (k + 1)) (x n)) (k + 1) n z.2), d k n z.2)) n

theorem pext {α β : Type} : ∀ {p q : α × β}, p.1 = q.1 → p.2 = q.2 → p = q
  | (_, _), (_, _), h1, h2 => by cases h1; cases h2; rfl

theorem ks_add (c : R) : ∀ k n (a b : KC R k n), KS K c k n (KA K k n a b) = KA K k n (KS K c k n a) (KS K c k n b)
  | 0, _, a, b => by show K.mul c (K.add a b) = K.add (K.mul c a) (K.mul c b); lib_ring
  | _ + 1, 0, _, _ => rfl
  | k + 1, n + 1, a, b => pext (ks_add c (k + 1) n a.1 b.1) (ks_add c k n a.2 b.2)

theorem ka4 : ∀ k n (p q r t : KC R k n), KA K k n (KA K k n p q) (KA K k n r t) = KA K k n (KA K k n p r) (KA K k n q t)
  | 0, _, p, q, r, t => by show K.add (K.add p q) (K.add r t) = K.add (K.add p r) (K.add q t); lib_ring
  | _ + 1, 0, _, _, _, _ => rfl
  | k + 1, n + 1, p, q, r, t => pext (ka4 (k + 1) n p.1 q.1 r.1 t.1) (ka4 k n p.2 q.2 r.2 t.2)

theorem ks_comm (c e : R) : ∀ k n (a : KC R k n), KS K c k n (KS K e k n a) = KS K e k n (KS K c k n a)
  | 0, _, a => by show K.mul c (K.mul e a) = K.mul e (K.mul c a); lib_ring
  | _ + 1, 0, _ => rfl
  | k + 1, n + 1, a => pext (ks_comm c e (k + 1) n a.1) (ks_comm c e k n a.2)

theorem cancel (c : R) : ∀ k n (u w : KC R k n), KA K k n (KA K k n u (KS K c k n w)) (KS K (K.neg c) k n w) = u
  | 0, _, u, w => by show K.add (K.add u (K.mul c w)) (K.mul (K.neg c) w) = u; lib_ring
  | _ + 1, 0, _, _ => rfl
  | k + 1, n + 1, u, w => pext (cancel c (k + 1) n u.1 w.1) (cancel c k n u.2 w.2)

theorem d_add : ∀ k n (a b : KC R (k + 1) n), d K x k n (KA K (k + 1) n a b) = KA K k n (d K x k n a) (d K x k n b)
  | 0, 0, _, _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | _ + 1, 0, _, _ => rfl
  | 0, n + 1, a, b => by
    show K.add (d K x 0 n (KA K 1 n a.1 b.1)) (K.mul (x n) (K.add a.2 b.2))
      = K.add (K.add (d K x 0 n a.1) (K.mul (x n) a.2)) (K.add (d K x 0 n b.1) (K.mul (x n) b.2))
    rw [d_add 0 n a.1 b.1]
    show K.add (K.add (d K x 0 n a.1) (d K x 0 n b.1)) (K.mul (x n) (K.add a.2 b.2)) = _
    lib_ring
  | k + 1, n + 1, a, b => pext (by
      show KA K (k + 1) n (d K x (k + 1) n (KA K (k + 2) n a.1 b.1)) (KS K (K.mul (sg K (k + 1)) (x n)) (k + 1) n (KA K (k + 1) n a.2 b.2))
        = KA K (k + 1) n (KA K (k + 1) n (d K x (k + 1) n a.1) (KS K (K.mul (sg K (k + 1)) (x n)) (k + 1) n a.2))
            (KA K (k + 1) n (d K x (k + 1) n b.1) (KS K (K.mul (sg K (k + 1)) (x n)) (k + 1) n b.2))
      rw [d_add (k + 1) n a.1 b.1, ks_add, ka4]) (d_add k n a.2 b.2)

theorem d_smul (c : R) : ∀ k n (a : KC R (k + 1) n), d K x k n (KS K c (k + 1) n a) = KS K c k n (d K x k n a)
  | 0, 0, _ => by show K.zero = K.mul c K.zero; lib_ring
  | _ + 1, 0, _ => rfl
  | 0, n + 1, a => by
    show K.add (d K x 0 n (KS K c 1 n a.1)) (K.mul (x n) (K.mul c a.2)) = K.mul c (K.add (d K x 0 n a.1) (K.mul (x n) a.2))
    rw [d_smul c 0 n a.1]
    show K.add (K.mul c (d K x 0 n a.1)) (K.mul (x n) (K.mul c a.2)) = _
    lib_ring
  | k + 1, n + 1, a => pext (by
      show KA K (k + 1) n (d K x (k + 1) n (KS K c (k + 2) n a.1)) (KS K (K.mul (sg K (k + 1)) (x n)) (k + 1) n (KS K c (k + 1) n a.2))
        = KS K c (k + 1) n (KA K (k + 1) n (d K x (k + 1) n a.1) (KS K (K.mul (sg K (k + 1)) (x n)) (k + 1) n a.2))
      rw [d_smul c (k + 1) n a.1, ks_add, ks_comm]) (d_smul c k n a.2)

/-- every element of the ideal (x₀, …, x_(n−1)) is a d-image of degree 1. -/
theorem surj (c : Nat → R) : ∀ n, ∃ w : KC R 1 n, d K x 0 n w = sm K (fun j => K.mul (c j) (x j)) n
  | 0 => ⟨(), rfl⟩
  | n + 1 => by
    match surj c n with
    | ⟨w, hw⟩ =>
      refine ⟨(w, c n), ?_⟩
      show K.add (d K x 0 n w) (K.mul (x n) (c n)) = K.add (sm K (fun j => K.mul (c j) (x j)) n) (K.mul (c n) (x n))
      rw [hw]
      lib_ring

/-- every d-image of degree 1 is in the ideal (x₀, …, x_(n−1)). -/
theorem img : ∀ n (u : KC R 1 n), InI K x n (d K x 0 n u)
  | 0, _ => ⟨fun _ => K.zero, rfl⟩
  | n + 1, u => by
    match img n u.1 with
    | ⟨c, hc⟩ =>
      refine ⟨fun j => if j = n then u.2 else c j, ?_⟩
      show K.add (d K x 0 n u.1) (K.mul (x n) u.2)
        = K.add (sm K (fun j => K.mul (if j = n then u.2 else c j) (x j)) n) (K.mul (if n = n then u.2 else c n) (x n))
      have e : sm K (fun j => K.mul (if j = n then u.2 else c j) (x j)) n = sm K (fun j => K.mul (c j) (x j)) n :=
        sm_ext K _ _ n (ab_mono _ _ (fun j hj => by
          show K.mul (if j = n then u.2 else c j) (x j) = K.mul (c j) (x j)
          rw [ite_neg' _ _ hj]) n (ab_ne n))
      rw [e, ite_pos' _ _ (rfl : n = n), ← hc]
      lib_ring

/-- **Koszul exactness**: for a regular sequence, H_(k+1)(x₀, …, x_(n−1); R) = 0 for every k and n. -/
theorem exact : ∀ n, Reg K x n → ∀ k (z : KC R (k + 1) n), d K x k n z = KZ K k n → ∃ w : KC R (k + 2) n, d K x (k + 1) n w = z
  | 0, _, _, _, _ => ⟨(), rfl⟩
  | n + 1, ⟨hreg, hx⟩, 0, z, hz => by
    have hz' : K.add (d K x 0 n z.1) (K.mul (x n) z.2) = K.zero := hz
    -- x_n v lies in the ideal, hence v does
    have hin : InI K x n (K.mul z.2 (x n)) := by
      match img K x n (KS K (K.neg K.one) 1 n z.1) with
      | ⟨c, hc⟩ =>
        refine ⟨c, ?_⟩
        rw [← hc, d_smul]
        show K.mul z.2 (x n) = K.mul (K.neg K.one) (d K x 0 n z.1)
        calc K.mul z.2 (x n) = K.add (K.mul (K.neg K.one) (d K x 0 n z.1)) (K.add (d K x 0 n z.1) (K.mul (x n) z.2)) := by lib_ring
          _ = _ := by rw [hz']; lib_ring
    match hx z.2 hin with
    | ⟨c, hc⟩ =>
      match surj K x c n with
      | ⟨w', hw'⟩ =>
        have hv : d K x 0 n w' = z.2 := hw'.trans hc.symm
        let s : R := K.mul (sg K 1) (x n)
        have hcyc : d K x 0 n (KA K 1 n z.1 (KS K (K.neg s) 1 n w')) = KZ K 0 n := by
          rw [d_add, d_smul, hv]
          show K.add (d K x 0 n z.1) (K.mul (K.neg (K.mul (K.neg K.one) (x n))) z.2) = K.zero
          calc _ = K.add (d K x 0 n z.1) (K.mul (x n) z.2) := by lib_ring
            _ = K.zero := hz'
        match exact n hreg 0 _ hcyc with
        | ⟨t, ht⟩ =>
          refine ⟨(t, w'), pext ?_ hv⟩
          show KA K 1 n (d K x 1 n t) (KS K s 1 n w') = z.1
          rw [ht]
          have e := cancel K (K.neg s) 1 n z.1 w'
          have e2 : K.neg (K.neg s) = s := neg_neg' K s
          rw [e2] at e
          exact e
  | n + 1, ⟨hreg, hx⟩, k + 1, z, hz => by
    have hz1 : KA K (k + 1) n (d K x (k + 1) n z.1) (KS K (K.mul (sg K (k + 1)) (x n)) (k + 1) n z.2) = KZ K (k + 1) n :=
      congrArg Prod.fst hz
    have hz2 : d K x k n z.2 = KZ K k n := congrArg Prod.snd hz
    match exact n hreg k z.2 hz2 with
    | ⟨w', hv⟩ =>
      let s : R := K.mul (sg K (k + 2)) (x n)
      have hcyc : d K x (k + 1) n (KA K (k + 2) n z.1 (KS K (K.neg s) (k + 2) n w')) = KZ K (k + 1) n := by
        rw [d_add, d_smul, hv]
        have es : K.neg s = K.mul (sg K (k + 1)) (x n) := by
          show K.neg (K.mul (K.neg (sg K (k + 1))) (x n)) = K.mul (sg K (k + 1)) (x n)
          lib_ring
        rw [es]
        exact hz1
      match exact n hreg (k + 1) _ hcyc with
      | ⟨t, ht⟩ =>
        refine ⟨(t, w'), pext ?_ hv⟩
        show KA K (k + 2) n (d K x (k + 2) n t) (KS K s (k + 2) n w') = z.1
        rw [ht]
        have e := cancel K (K.neg s) (k + 2) n z.1 w'
        have e2 : K.neg (K.neg s) = s := neg_neg' K s
        rw [e2] at e
        exact e

end KoszulAll

#print axioms KoszulAll.pext
#print axioms KoszulAll.ks_add
#print axioms KoszulAll.ka4
#print axioms KoszulAll.ks_comm
#print axioms KoszulAll.cancel
#print axioms KoszulAll.d_add
#print axioms KoszulAll.d_smul
#print axioms KoszulAll.surj
#print axioms KoszulAll.img
#print axioms KoszulAll.exact
