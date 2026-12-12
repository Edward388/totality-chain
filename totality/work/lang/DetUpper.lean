/-
  lang/DetUpper — determinant tools for Trager norms (LGL P2d-0, T4): **upper block-triangular determinants, every
  size**. Columns X (k of them) that vanish from row k on, followed by any columns Y (m of them):
      det (m + k) (X ++ Y) = det k X · det m (Y with its first k rows dropped).
  The companion of DetBlock.det_block (there the second block vanishes on the first k rows).
    ZBl r X        every column of X vanishes in the rows r, r + 1, …
    zb_map, zb_del ZBl (r + 1) X ⇒ ZBl r (X shifted up); deleting a column keeps ZBl
    len_del        (pre ++ x :: xs).length = N + 1 ⇒ (pre ++ xs).length = N
    walkA          a Laplace walk over columns satisfying ZBl whose minors vanish is 0
    det_low        r + 1 columns that vanish from row r on (among any columns) give determinant 0
    lapS_mulZ      DetBlock.lapS_mul for walks over columns satisfying ZBl
    det_upper      the block formula above
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.DetBlock

namespace DetUpper

open DetChain DetN DetTri DetBlock

variable {R : Type} (K : CRing R)

/-- every column of the list vanishes in the rows r, r + 1, …. -/
def ZBl (r : Nat) : List (Nat → R) → Prop
  | [] => True
  | c :: cs => (∀ i, r ≤ i → c i = K.zero) ∧ ZBl r cs

theorem zb_map (r : Nat) : ∀ X : List (Nat → R), ZBl K (r + 1) X → ZBl K r (X.map shc)
  | [], _ => trivial
  | _ :: X, ⟨h, hX⟩ => ⟨fun i hi => h (i + 1) (Nat.succ_le_succ hi), zb_map r X hX⟩

theorem zb_del (r : Nat) (c : Nat → R) (cs : List (Nat → R)) : ∀ pre : List (Nat → R),
    ZBl K r (pre ++ c :: cs) → ZBl K r (pre ++ cs)
  | [], h => h.2
  | _ :: pre, ⟨h, hX⟩ => ⟨h, zb_del r c cs pre hX⟩

theorem len_del {A : Type} (x : A) (xs : List A) (N : Nat) : ∀ pre : List A,
    (pre ++ x :: xs).length = N + 1 → (pre ++ xs).length = N
  | [], h => Nat.succ.inj h
  | _ :: pre, h => by
    cases N with
    | zero =>
      have h' : (pre ++ x :: xs).length = 0 := Nat.succ.inj h
      rw [len_app'] at h'
      exact absurd h' (FTAChain.succ_ne_zero' _)
    | succ N =>
      show (pre ++ xs).length + 1 = N + 1
      rw [len_del x xs N pre (Nat.succ.inj h)]

/-- **a walk over columns satisfying ZBl whose minors vanish is 0.** -/
theorem walkA (D : List (Nat → R) → R) (suf : List (Nat → R)) (r L m : Nat)
    (hD : ∀ l : List (Nat → R), ZBl K r l → l.length = L → (l ++ suf).length = m → D ((l ++ suf).map shc) = K.zero) :
    ∀ (xs pre : List (Nat → R)), ZBl K r (pre ++ xs) → (pre ++ xs).length = L + 1 →
      ((pre ++ xs) ++ suf).length = m + 1 → lapS K D pre xs suf = K.zero
  | [], _, _, _, _ => rfl
  | x :: xs, pre, hz, hL, hm => by
    have hz' : ZBl K r (pre ++ xs) := zb_del K r x xs pre hz
    have hL' : (pre ++ xs).length = L := len_del x xs L pre hL
    have hm1 : (pre ++ x :: (xs ++ suf)).length = m + 1 := by
      rw [app_assoc'] at hm
      exact hm
    have hm' : ((pre ++ xs) ++ suf).length = m := by
      rw [app_assoc']
      exact len_del x (xs ++ suf) m pre hm1
    have h1 : D ((pre ++ (xs ++ suf)).map shc) = K.zero := by
      rw [← app_assoc']
      exact hD (pre ++ xs) hz' hL' hm'
    have e : (pre ++ [x]) ++ xs = pre ++ x :: xs := app_assoc' pre [x] xs
    have hz2 : ZBl K r ((pre ++ [x]) ++ xs) := by rw [e]; exact hz
    have hL2 : ((pre ++ [x]) ++ xs).length = L + 1 := by rw [e]; exact hL
    have hm2 : (((pre ++ [x]) ++ xs) ++ suf).length = m + 1 := by rw [e]; exact hm
    show K.add (sgn K pre.length (K.mul (x 0) (D ((pre ++ (xs ++ suf)).map shc)))) (lapS K D (pre ++ [x]) xs suf)
      = K.zero
    rw [h1, mul_zero, sgn_zero, walkA D suf r L m hD xs (pre ++ [x]) hz2 hL2 hm2, K.zero_add]

/-- **r + 1 columns that vanish from row r on give determinant 0**, whatever columns follow them. -/
theorem det_low : ∀ (r n : Nat) (X Y : List (Nat → R)), r + 1 ≤ X.length → ZBl K r X →
    (X ++ Y).length = n → det K n (X ++ Y) = K.zero
  | 0, _, [], _, hX, _, _ => absurd hX (Nat.not_succ_le_zero 0)
  | 0, n, x :: X, Y, _, ⟨h0, _⟩, hl => det_zero_col K n [] (X ++ Y) x hl (fun i _ => h0 i (Nat.zero_le i))
  | _ + 1, _, [], _, hX, _, _ => absurd hX (Nat.not_succ_le_zero _)
  | r + 1, 0, x :: X, Y, _, _, hl => absurd hl (FTAChain.succ_ne_zero' _)
  | r + 1, m + 1, x :: X, Y, hX, hz, hl => by
    have hXr : r + 1 ≤ X.length := Nat.le_of_succ_le_succ hX
    rw [det_succ, lapS_split K (det K m) [] (x :: X) Y []]
    have hA : lapS K (det K m) [] (x :: X) (Y ++ []) = K.zero := by
      apply walkA K (det K m) (Y ++ []) (r + 1) X.length m
      · intro l hzl hll hlm
        have h1 : r + 1 ≤ (l.map shc).length := by
          rw [len_map', hll]
          exact hXr
        have h3 : (l.map shc ++ (Y ++ []).map shc).length = m := by
          rw [← map_app', len_map']
          exact hlm
        rw [map_app']
        exact det_low r m (l.map shc) ((Y ++ []).map shc) h1 (zb_map K r l hzl) h3
      · exact hz
      · rfl
      · show ((x :: X) ++ (Y ++ [])).length = m + 1
        rw [app_nil']
        exact hl
    have hB : lapS K (det K m) ([] ++ (x :: X)) Y [] = K.zero := by
      apply lapS_vanish K (det K m) m [] Y ([] ++ (x :: X))
      · intro zs hzs
        have e : ((([] ++ (x :: X)) ++ zs) ++ []).map shc = (x :: X).map shc ++ zs.map shc := by
          rw [app_nil']
          exact map_app' shc (x :: X) zs
        rw [e]
        apply det_low r m ((x :: X).map shc) (zs.map shc)
        · rw [len_map']
          exact Nat.le_of_succ_le hX
        · exact zb_map K r (x :: X) hz
        · rw [← e, len_map']
          exact hzs
      · show (((x :: X) ++ Y) ++ []).length = m + 1
        rw [app_nil']
        exact hl
    rw [hA, hB, K.zero_add]

/-- DetBlock.lapS_mul for walks over columns satisfying ZBl. -/
theorem lapS_mulZ (D D' : List (Nat → R) → R) (Xv : R) (B : List (Nat → R)) (k r : Nat)
    (H : ∀ zs : List (Nat → R), ZBl K r zs → zs.length = k → D ((zs ++ B).map shc) = K.mul (D' (zs.map shc)) Xv) :
    ∀ (xs pre : List (Nat → R)), ZBl K r (pre ++ xs) → (pre ++ xs).length = k + 1 →
      lapS K D pre xs B = K.mul (lapS K D' pre xs []) Xv
  | [], _, _, _ => by
    show K.zero = K.mul K.zero Xv
    rw [zero_mul' K]
  | x :: xs, pre, hz, hl => by
    have hk : (pre ++ xs).length = k := len_del x xs k pre hl
    have e : (pre ++ [x]) ++ xs = pre ++ x :: xs := app_assoc' pre [x] xs
    have hz2 : ZBl K r ((pre ++ [x]) ++ xs) := by rw [e]; exact hz
    have hl' : ((pre ++ [x]) ++ xs).length = k + 1 := by rw [e]; exact hl
    show K.add (sgn K pre.length (K.mul (x 0) (D ((pre ++ (xs ++ B)).map shc)))) (lapS K D (pre ++ [x]) xs B)
      = K.mul (K.add (sgn K pre.length (K.mul (x 0) (D' ((pre ++ (xs ++ [])).map shc)))) (lapS K D' (pre ++ [x]) xs [])) Xv
    rw [← app_assoc' pre xs B, H (pre ++ xs) (zb_del K r x xs pre hz) hk,
      lapS_mulZ D D' Xv B k r H xs (pre ++ [x]) hz2 hl', app_nil', sgn_fac]
    lib_ring

/-- **Upper block-triangular determinant.** -/
theorem det_upper (m : Nat) : ∀ (k : Nat) (X Y : List (Nat → R)), X.length = k → Y.length = m → ZBl K k X →
    det K (m + k) (X ++ Y) = K.mul (det K k X) (det K m (shN k Y))
  | 0, [], Y, _, _, _ => (K.one_mul _).symm
  | 0, _ :: _, _, hX, _, _ => Nat.noConfusion hX
  | k + 1, X, Y, hX, hY, hz => by
    have H : ∀ zs : List (Nat → R), ZBl K (k + 1) zs → zs.length = k →
        det K (m + k) ((zs ++ (Y ++ [])).map shc) = K.mul (det K k (zs.map shc)) (det K m (shN k (Y.map shc))) :=
      fun zs hzs hl => by
        rw [app_nil', map_app']
        exact det_upper m k (zs.map shc) (Y.map shc) ((len_map' shc zs).trans hl) ((len_map' shc Y).trans hY)
          (zb_map K k zs hzs)
    show lapS K (det K (m + k)) [] (X ++ Y) [] = K.mul (lapS K (det K k) [] X []) (det K m (shN k (Y.map shc)))
    rw [lapS_split K (det K (m + k)) [] X Y []]
    have hB : lapS K (det K (m + k)) ([] ++ X) Y [] = K.zero := by
      apply lapS_vanish K (det K (m + k)) (m + k) [] Y ([] ++ X)
      · intro zs hzs
        have e : ((([] ++ X) ++ zs) ++ []).map shc = X.map shc ++ zs.map shc := by
          rw [app_nil']
          exact map_app' shc X zs
        rw [e]
        apply det_low K k (m + k) (X.map shc) (zs.map shc)
        · rw [len_map', hX]
          exact Nat.le_refl _
        · exact zb_map K k X hz
        · rw [← e, len_map']
          exact hzs
      · show ((X ++ Y) ++ []).length = m + k + 1
        rw [app_nil', len_app', hX, hY, Nat.add_comm (k + 1) m]
        rfl
    rw [hB, add_zero' K]
    exact lapS_mulZ K (det K (m + k)) (det K k) _ (Y ++ []) k (k + 1) H X [] hz hX

end DetUpper

#print axioms DetUpper.zb_map
#print axioms DetUpper.zb_del
#print axioms DetUpper.len_del
#print axioms DetUpper.walkA
#print axioms DetUpper.det_low
#print axioms DetUpper.lapS_mulZ
#print axioms DetUpper.det_upper
