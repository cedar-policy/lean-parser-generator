permit(principal, action == Action::"view", resource)
when { resource.public }

forbid(principal, action, resource)
unless { principal.verified };
