module

public import C97a.CertLoCore

@[expose] public section

namespace ErdosC97a

lemma loBlock_10 : checkLoBlock4 10 = true := by decide +kernel
lemma loBlock_11 : checkLoBlock4 11 = true := by decide +kernel
lemma loBlock_12 : checkLoBlock4 12 = true := by decide +kernel
lemma loBlock_13 : checkLoBlock4 13 = true := by decide +kernel
lemma loBlock_14 : checkLoBlock4 14 = true := by decide +kernel

end ErdosC97a
