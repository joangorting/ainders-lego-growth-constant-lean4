module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_1 : checkGFRangeFast 72 144 = true := by decide +kernel
lemma gp_shard_1 : checkGPRangeFast 68 136 = true := by decide +kernel

end LegoMu.UBCert
