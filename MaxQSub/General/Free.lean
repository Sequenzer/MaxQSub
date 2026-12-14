import MaxQSub.General.Elementary
import Mathlib.LinearAlgebra.Span.Basic

namespace MaxQSub.General

variable {N : ℕ}

abbrev Kernel (N : ℕ) := Word N → Word N → ℂ

def idKernel (N a : ℕ) : Kernel N := fun I J => if I = J ∧ J.length = a then 1 else 0

inductive IsFree (a : ℕ) : ℕ → Kernel N → Prop
  | id : IsFree a a (idKernel N a)
  | cap {b x T} (hx : x ≤ b) : IsFree a (b + 1) T → IsFree a b (cap x T)
  | merge {b x T} (hx : x < b) : IsFree a (b + 1) T → IsFree a b (merge x T)
  | single {b x T} (hx : x ≤ b) : IsFree a b T → IsFree a (b + 1) (single x T)
  | dup {b x T} (hx : x < b) : IsFree a b T → IsFree a (b + 1) (dup x T)
  | add {b T S} : IsFree a b T → IsFree a b S → IsFree a b (T + S)
  | smul {b T} (c : ℂ) : IsFree a b T → IsFree a b (c • T)
  | congr {b T S} : IsFree a b T → (∀ I, I.length = b → S I = T I) → IsFree a b S

inductive Reduction (a : ℕ) : ℕ → Kernel N → Prop
  | id : Reduction a a (idKernel N a)
  | cap {b x T} (hx : x ≤ b) : Reduction a (b + 1) T → Reduction a b (cap x T)
  | merge {b x T} (hx : x < b) : Reduction a (b + 1) T → Reduction a b (merge x T)

inductive NormalForm (a : ℕ) : ℕ → Kernel N → Prop
  | reduction {b T} : Reduction a b T → NormalForm a b T
  | single {b x T} (hx : x ≤ b) : NormalForm a b T → NormalForm a (b + 1) (single x T)
  | dup {b x T} (hx : x < b) : NormalForm a b T → NormalForm a (b + 1) (dup x T)

def Spanned (a b : ℕ) (T : Kernel N) : Prop :=
  ∃ S ∈ Submodule.span ℂ {S | NormalForm a b S}, ∀ I, I.length = b → T I = S I

namespace Spanned

variable {a b : ℕ} {T S : Kernel N}

theorem of_normalForm (h : NormalForm a b T) : Spanned a b T :=
  ⟨T, Submodule.subset_span h, fun _ _ => rfl⟩

theorem congr (h : Spanned a b T) (hS : ∀ I, I.length = b → S I = T I) : Spanned a b S :=
  let ⟨R, hR, hT⟩ := h
  ⟨R, hR, fun I hI => (hS I hI).trans (hT I hI)⟩

theorem add (hT : Spanned a b T) (hS : Spanned a b S) : Spanned a b (T + S) :=
  let ⟨R, hR, h⟩ := hT
  let ⟨R', hR', h'⟩ := hS
  ⟨R + R', add_mem hR hR', fun I hI => by rw [Pi.add_apply, Pi.add_apply, h I hI, h' I hI]⟩

theorem smul (c : ℂ) (hT : Spanned a b T) : Spanned a b (c • T) :=
  let ⟨R, hR, h⟩ := hT
  ⟨c • R, Submodule.smul_mem _ c hR, fun I hI => by rw [Pi.smul_apply, Pi.smul_apply, h I hI]⟩

theorem zero : Spanned a b (0 : Kernel N) := ⟨0, zero_mem _, fun _ _ => rfl⟩

theorem map {b' : ℕ} (L : Kernel N →ₗ[ℂ] Kernel N)
    (hL : ∀ {T S : Kernel N}, (∀ I, I.length = b → T I = S I) →
      ∀ I, I.length = b' → L T I = L S I)
    (hN : ∀ {S}, NormalForm a b S → Spanned a b' (L S)) (h : Spanned a b T) :
    Spanned a b' (L T) := by
  have key : ∀ S ∈ Submodule.span ℂ {S | NormalForm a b S}, Spanned a b' (L S) := by
    intro S hS
    induction hS using Submodule.span_induction with
    | mem S hS => exact hN hS
    | zero => simpa using zero
    | add S R _ _ hS hR => simpa using hS.add hR
    | smul c S _ hS => simpa using hS.smul c
  obtain ⟨S, hS, hT⟩ := h
  exact (key S hS).congr (hL hT)

theorem single {x : ℕ} (hx : x ≤ b) (h : Spanned a b T) : Spanned a (b + 1) (single x T) :=
  h.map (singleL x) (fun h _ => single_congr h) fun hS => of_normalForm (.single hx hS)

theorem dup {x : ℕ} (hx : x < b) (h : Spanned a b T) : Spanned a (b + 1) (dup x T) :=
  h.map (dupL x) (fun h _ => dup_congr h) fun hS => of_normalForm (.dup hx hS)

theorem cap_normalForm {c x : ℕ} (hT : NormalForm a c T) (hc : c = b + 1) (hx : x ≤ b) :
    Spanned a b (cap x T) := by
  induction hT generalizing b x with
  | reduction h =>
    subst hc
    exact of_normalForm (.reduction (.cap hx h))
  | @single c y T hy hT ih =>
    obtain rfl : c = b := by omega
    rcases lt_trichotomy x y with h | rfl | h
    · obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ z, c = z + 1 := ⟨c - 1, by omega⟩
      exact ((ih rfl (by omega)).single (by omega)).congr fun I _ =>
        cap_single_of_le T I (by omega)
    · exact ((of_normalForm hT).smul N).congr fun I hI => cap_single_self T I (by omega)
    · obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ z, c = z + 1 := ⟨c - 1, by omega⟩
      exact ((ih rfl (by omega)).single (by omega)).congr fun I _ =>
        cap_single_of_ge T I (by omega)
  | @dup c y T hy hT ih =>
    obtain rfl : c = b := by omega
    obtain ⟨c, rfl⟩ : ∃ z, c = z + 1 := ⟨c - 1, by omega⟩
    rcases lt_trichotomy x y with h | rfl | h
    · obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      exact ((ih rfl (by omega)).dup (by omega)).congr fun I _ => cap_dup_of_le T I (by omega)
    · exact (of_normalForm hT).congr fun I hI => cap_dup_self T I (by omega)
    · obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
      rcases (show y ≤ x by omega).eq_or_lt with rfl | h
      · exact (of_normalForm hT).congr fun I hI => cap_dup_succ T I (by omega)
      · exact ((ih rfl (by omega)).dup (by omega)).congr fun I _ => cap_dup_of_gt T I h

theorem merge_normalForm {c x : ℕ} (hT : NormalForm a c T) (hc : c = b + 1) (hx : x < b) :
    Spanned a b (merge x T) := by
  induction hT generalizing b x with
  | reduction h =>
    subst hc
    exact of_normalForm (.reduction (.merge hx h))
  | @single c y T hy hT ih =>
    obtain rfl : c = b := by omega
    obtain ⟨c, rfl⟩ : ∃ z, c = z + 1 := ⟨c - 1, by omega⟩
    rcases lt_trichotomy x y with h | rfl | h
    · obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      rcases (show x ≤ y by omega).eq_or_lt with rfl | h
      · exact (of_normalForm hT).congr fun I hI => merge_single_succ T I (by omega)
      · exact ((ih rfl (by omega)).single (by omega)).congr fun I _ => merge_single_of_lt T I h
    · exact (of_normalForm hT).congr fun I hI => merge_single_self T I (by omega)
    · obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
      exact ((ih rfl (by omega)).single (by omega)).congr fun I _ =>
        merge_single_of_ge T I (by omega)
  | @dup c y T hy hT ih =>
    obtain rfl : c = b := by omega
    obtain ⟨c, rfl⟩ : ∃ z, c = z + 1 := ⟨c - 1, by omega⟩
    rcases lt_trichotomy x y with h | rfl | h
    · obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
      rcases (show x ≤ y by omega).eq_or_lt with rfl | h
      · exact ((ih rfl (by omega)).dup (by omega)).congr fun I _ => merge_dup_succ_right T I x
      · exact ((ih rfl (by omega)).dup (by omega)).congr fun I _ => merge_dup_of_lt T I h
    · exact (of_normalForm hT).congr fun I hI => merge_dup_self T I (by omega)
    · obtain ⟨x, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
      rcases (show y ≤ x by omega).eq_or_lt with rfl | h
      · exact ((ih rfl (by omega)).dup (by omega)).congr fun I _ => merge_dup_succ_left T I y
      · exact ((ih rfl (by omega)).dup (by omega)).congr fun I _ => merge_dup_of_gt T I h

end Spanned

theorem IsFree.spanned {a b : ℕ} {T : Kernel N} (h : IsFree a b T) : Spanned a b T := by
  induction h with
  | id => exact .of_normalForm (.reduction .id)
  | cap hx _ ih =>
    exact ih.map (capL _) (fun h _ => cap_congr hx h) fun hS => .cap_normalForm hS rfl hx
  | merge hx _ ih =>
    exact ih.map (mergeL _) (fun h _ => merge_congr hx h) fun hS => .merge_normalForm hS rfl hx
  | single hx _ ih => exact ih.single hx
  | dup hx _ ih => exact ih.dup hx
  | add _ _ hT hS => exact hT.add hS
  | smul c _ ih => exact ih.smul c
  | congr _ hS ih => exact ih.congr hS

end MaxQSub.General
