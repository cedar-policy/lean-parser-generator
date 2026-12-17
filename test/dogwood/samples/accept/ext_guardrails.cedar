permit(principal, action, resource) when guardrails { context.x > 5 } unless guardrails
{ false };
