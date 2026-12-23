module

public import LegoMu.UBCertFast

@[expose] public section

namespace LegoMu.UBCert

lemma gf_shard_0 : checkGFRangeFast 0 72 = true := by decide +kernel
lemma gp_shard_0 : checkGPRangeFast 0 68 = true := by decide +kernel

end LegoMu.UBCert
